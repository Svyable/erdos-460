/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import Lean

/-!
# Fidelity ledger extractor (library part)

Reads a fidelity ledger (`svyable-fidelity-ledger/v1` JSON) and writes, for the current
environment, the facts the checker needs:

* for every declaration the ledger names: its kind, module and a fingerprint;
* for every definition defined in this repository (not Mathlib, not the toolchain, not a
  `.lake/packages` dependency) reached from a ledger theorem's statement: the same, plus the
  repository definitions it refers to (`deps`);
* for every ledger theorem and check: the repository definitions reached from its conclusion
  and from its hypotheses (split by `forallTelescope`), and `collectAxioms`.

The fingerprint of a definition mixes `Expr.hash` of its type and value with the
fingerprints of the compiler-generated auxiliaries it uses (matchers, `_proof_*`, …), so any
change to the definition or to its equations changes the fingerprint.  Theorems are skipped
when walking definitions: proofs do not change what a definition means.

Method credit: Anthropic and David Jordan's Golden Library (formal-math-library), whose
conductor caps every result's faithfulness by the weakest definition beneath it and marks
dependents as draft when a definition is unfrozen.
-/

open Lean Meta Elab Command

namespace FidelityLedger

/-- A module is internal when its `.olean` is neither in the toolchain nor in `.lake/packages`. -/
def moduleIsInternal (sysroot : String) (m : Name) : IO Bool := do
  try
    let p := (← findOLean m).toString
    return !(p.startsWith sysroot) && !((p.splitOn "/.lake/packages/").length > 1)
  catch _ => return false

structure St where
  modCache : Std.HashMap Name Bool := {}
  fp : Std.HashMap Name UInt64 := {}
  deps : Std.HashMap Name (Array Name) := {}

abbrev M := StateRefT St CommandElabM

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.allImportedModuleNames[i.toNat]!
  | none => env.mainModule

def isInternal (sysroot : String) (n : Name) : M Bool := do
  let env ← getEnv
  let m := moduleOf env n
  if m == env.mainModule then return true
  match (← get).modCache.get? m with
  | some b => return b
  | none =>
    let b ← moduleIsInternal sysroot m
    modify fun s => { s with modCache := s.modCache.insert m b }
    return b

def isAux (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || n.isImplementationDetail || isAuxRecursor env n ||
    isNoConfusion env n || Meta.isMatcherCore env n ||
    (match env.find? n with | some (.recInfo _) => true | _ => false)

/-- Constants whose meaning matters: definitions, inductives, opaques, axioms (not theorems). -/
def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

/-- Constructors stand for their inductive type. -/
def canon (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.ctorInfo c) => c.induct
  | _ => n

def bodyExprs (env : Environment) (ci : ConstantInfo) : Array Expr :=
  match ci with
  | .defnInfo d => #[d.type, d.value]
  | .opaqueInfo d => #[d.type, d.value]
  | .inductInfo d =>
      #[d.type] ++ d.ctors.toArray.filterMap fun c => (env.find? c).map (·.type)
  | ci => #[ci.type]

/-- Fingerprint and direct internal dependencies of one internal constant. -/
partial def visit (sysroot : String) (n : Name) : M Unit := do
  if (← get).fp.contains n then return
  let env ← getEnv
  let some ci := env.find? n | return
  modify fun s => { s with fp := s.fp.insert n 0 }  -- cycle guard
  let mut h : UInt64 := mixHash (hash n) (hash (kindOf ci))
  let mut ds : Array Name := #[]
  for e in bodyExprs env ci do
    h := mixHash h e.hash
    for c in e.getUsedConstants do
      let c := canon env c
      if c == n then continue
      let some cci := env.find? c | continue
      if cci matches .thmInfo _ then continue
      unless ← isInternal sysroot c do continue
      if isAux env c then
        visit sysroot c
        h := mixHash h ((← get).fp.getD c 0)
        for d in (← get).deps.getD c #[] do
          unless ds.contains d || d == n do ds := ds.push d
      else
        visit sysroot c
        unless ds.contains c do ds := ds.push c
  modify fun s => { s with fp := s.fp.insert n h, deps := s.deps.insert n ds }

/-- Internal non-auxiliary definitions reached from an expression, transitively. -/
partial def closureOf (sysroot : String) (es : Array Expr) : M (Array Name) := do
  let env ← getEnv
  let mut todo : Array Name := #[]
  for e in es do
    for c in e.getUsedConstants do
      let c := canon env c
      let some cci := env.find? c | continue
      if cci matches .thmInfo _ then continue
      if ← isInternal sysroot c then
        if isAux env c then
          visit sysroot c
          todo := todo ++ (← get).deps.getD c #[]
        else todo := todo.push c
  let mut seen : Array Name := #[]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.push c
    visit sysroot c
    todo := todo ++ (← get).deps.getD c #[]
  return seen.qsort (·.toString < ·.toString)

def hex (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "0x" ++ "".pushn '0' (16 - s.length) ++ s

def namesJson (xs : Array Name) : Json := Json.arr (xs.map (Json.str ·.toString))

def strArr (j : Json) (k : String) : Array String :=
  match j.getObjValAs? (Array Json) k with
  | .ok a => a.filterMap fun x => (x.getStr?).toOption
  | .error _ => #[]

/-- Every declaration name the ledger mentions, split into definitions and theorems. -/
def ledgerNames (j : Json) : Array String × Array String := Id.run do
  let mut defs : Array String := #[]
  let mut thms : Array String := #[]
  for key in ["definitions", "walls"] do
    if let .ok a := j.getObjValAs? (Array Json) key then
      for d in a do
        if let .ok s := d.getObjValAs? String "decl" then defs := defs.push s
        for k in ["verified_by", "planted", "witness", "agreement"] do
          if let .ok cs := d.getObjValAs? (Array Json) k then
            for c in cs do
              if let .ok s := c.getObjValAs? String "decl" then thms := thms.push s
  if let .ok a := j.getObjValAs? (Array Json) "theorems" then
    for t in a do
      if let .ok s := t.getObjValAs? String "decl" then thms := thms.push s
  return (defs, thms)

def run (ledgerPath outPath : System.FilePath) : CommandElabM Unit := do
  let sysroot := (← findSysroot).toString
  let j ← match Json.parse (← IO.FS.readFile ledgerPath) with
    | .ok j => pure j
    | .error e => throwError "ledger parse error: {e}"
  let (defs, thms) := ledgerNames j
  let act : M Json := do
    let env ← getEnv
    let mut thmOut : Array (String × Json) := #[]
    let mut missing : Array String := #[]
    for s in thms do
      let n := s.toName
      let some ci := env.find? n | missing := missing.push s; continue
      let (hyps, concl) ← liftTermElabM <| forallTelescope ci.type fun xs b => do
        let hs ← xs.mapM fun x => inferType x
        return (hs, b)
      let cc ← closureOf sysroot #[concl]
      let hc ← closureOf sysroot hyps
      let ax ← liftCoreM <| collectAxioms n
      thmOut := thmOut.push (s, Json.mkObj [
        ("kind", kindOf ci), ("module", (moduleOf env n).toString),
        ("statement_hash", hex ci.type.hash),
        ("conclusion_closure", namesJson cc), ("hypothesis_closure", namesJson hc),
        ("axioms", namesJson (ax.qsort (·.toString < ·.toString)))])
    for s in defs do
      let n := s.toName
      if (env.find? n).isNone then missing := missing.push s
      else visit sysroot n
    let st ← get
    let mut consts : Array (String × Json) := #[]
    let keys := (st.fp.toArray.map (·.1)).qsort (·.toString < ·.toString)
    for n in keys do
      if isAux env n then continue
      let some ci := env.find? n | continue
      consts := consts.push (n.toString, Json.mkObj [
        ("kind", kindOf ci), ("module", (moduleOf env n).toString),
        ("fingerprint", hex (st.fp.getD n 0)),
        ("deps", namesJson ((st.deps.getD n #[]).qsort (·.toString < ·.toString)))])
    return Json.mkObj [
      ("schema", "svyable-fidelity-extract/v1"),
      ("lean_version", Lean.versionString),
      ("missing", Json.arr (missing.map Json.str)),
      ("constants", Json.mkObj consts.toList),
      ("theorems", Json.mkObj thmOut.toList)]
  let (out, _) ← act.run {}
  IO.FS.writeFile outPath (out.pretty 100 ++ "\n")
  logInfo m!"fidelity extract written to {outPath}"

end FidelityLedger
