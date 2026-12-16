#!/usr/bin/env bash
# Isolated release-pinned compatibility and axiom experiment; never edits the root lock.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$root"/{Finite,Oscillation,SieveCounts,Audit,TauDeadline}.lean "$work/"
python3 "$root/scripts/check_reciprocal_selberg.py"
python3 "$root/scripts/check_delayed_cover.py"
python3 "$root/scripts/check_semiprime_deadlines.py"
python3 "$root/scripts/check_owner_cover.py"
python3 "$root/scripts/check_signed_prime_dual.py"
node "$root/scripts/check_owner_factor_localization.js"
cd "$work"
cat > lean-toolchain <<'EOF'
leanprover/lean4:v4.37.0-rc1
EOF
cat > lakefile.toml <<'EOF'
name = "Erdos460TauPilot"
defaultTargets = ["Finite", "Oscillation", "SieveCounts", "TauSieveProbe", "TauDeadline"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"

[[require]]
name = "TauCeti"
git = "https://github.com/TauCetiProject/TauCeti"
rev = "e0e414ce57522ba17560057ad0d7f2edab91bf0c"

[[lean_lib]]
name = "Finite"
[[lean_lib]]
name = "Oscillation"
[[lean_lib]]
name = "SieveCounts"
[[lean_lib]]
name = "TauSieveProbe"

[[lean_lib]]
name = "TauDeadline"
EOF
cat > lake-manifest.json <<'EOF'
{
  "version": "1.3.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "url": "https://github.com/TauCetiProject/TauCeti",
      "type": "git",
      "subDir": null,
      "scope": "",
      "rev": "e0e414ce57522ba17560057ad0d7f2edab91bf0c",
      "name": "TauCeti",
      "manifestFile": "lake-manifest.json",
      "inputRev": "e0e414ce57522ba17560057ad0d7f2edab91bf0c",
      "inherited": false,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/mathlib4",
      "type": "git",
      "subDir": null,
      "scope": "",
      "rev": "31ce06eaadf4a200c0e1407c5f10953cf606b8f8",
      "name": "mathlib",
      "manifestFile": "lake-manifest.json",
      "inputRev": "31ce06eaadf4a200c0e1407c5f10953cf606b8f8",
      "inherited": false,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/plausible",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "0d8633efc105d6b15b59a8103614ae0291ee8827",
      "name": "plausible",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/LeanSearchClient",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "146200e1ecbf7397e361475b5c0905adc5fe0670",
      "name": "LeanSearchClient",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/import-graph",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "cf947504529b8e2ee114e852133d13e4ac923e9b",
      "name": "importGraph",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/ProofWidgets4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "197b8bdfd8bbfea6dff6ac04170a710b231c3aaa",
      "name": "proofwidgets",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/aesop",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "637fdbb8689a3387a82568b07355231f892144d7",
      "name": "aesop",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/quote4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "ad0c9f87cfe7b41b93446472004724a1646a22f4",
      "name": "Qq",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/batteries",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "87486d547af639cb39c01f0d2f8025aa47d7dde1",
      "name": "batteries",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover/lean4-cli",
      "type": "git",
      "subDir": null,
      "scope": "leanprover",
      "rev": "c830de39b67d5d447d854a4e390fff9bb0a9c897",
      "name": "Cli",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.37.0-rc1",
      "inherited": true,
      "configFile": "lakefile.toml"
    }
  ],
  "name": "Erdos460TauPilot",
  "lakeDir": ".lake",
  "fixedToolchain": false
}
EOF
cat > TauSieveProbe.lean <<'EOF'
module
public import TauCeti.NumberTheory.SelbergSieve
public import TauCeti.NumberTheory.SelbergSieve.Bounds
@[expose] public section

-- A reusable upper-bound interface with the finite normalizer left explicit.
-- This is not a lower sieve or a proof of pointwise divergence.
theorem erdos460_selberg_upper (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / s.truncatedSelbergSum z +
      s.errSum (BoundingSieve.lambdaSquared (s.selbergWeights z)) := by
  exact s.siftedSum_le_totalMass_div_truncatedSelbergSum_add_errSum hz

-- Unit weights and reciprocal local density on a finite set of labels.
noncomputable def reciprocalUnitSieve (A : Finset ℕ) (P : ℕ)
    (hP : Squarefree P) : BoundingSieve where
  support := A
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (A.card : ℝ)
  nu := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
  nu_mult := ⟨by simp, by intro a b _; simp [Nat.cast_mul, mul_comm]⟩
  nu_pos_of_prime := by intro p hp _; exact inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

-- The released normalizer comparison with the full error retained.
theorem erdos460_log_upper (s : BoundingSieve) {z : ℝ} (hz : 1 < z)
    (hMass : 0 ≤ s.totalMass)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → (p : ℝ)⁻¹ ≤ s.nu p) :
    s.siftedSum ≤ s.totalMass / Real.log z +
      s.errSum (BoundingSieve.lambdaSquared (s.selbergWeights z)) := by
  have hG : Real.log z ≤ s.truncatedSelbergSum z := by
    simpa only [BoundingSieve.truncatedSelbergSum_def] using
      s.log_le_sum_selbergTerms z (zero_le_one.trans hz.le) hP hnu
  exact (erdos460_selberg_upper s hz.le).trans
    (add_le_add_left (div_le_div_of_nonneg_left hMass (Real.log_pos hz) hG) _)

theorem reciprocalUnitSieve_log_upper (A : Finset ℕ) (P : ℕ) (hP : Squarefree P)
    {z : ℝ} (hz : 1 < z)
    (hSupport : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → p ∣ P) :
    let s := reciprocalUnitSieve A P hP
    s.siftedSum ≤ (A.card : ℝ) / Real.log z +
      s.errSum (BoundingSieve.lambdaSquared (s.selbergWeights z)) := by
  exact erdos460_log_upper (reciprocalUnitSieve A P hP) hz
    (Nat.cast_nonneg _) hSupport (fun _ _ _ => le_rfl)
EOF
# Check that the release's original declarations elaborate and use approved axioms.
cat > TauAudit.lean <<'EOF'
module
import TauSieveProbe
import TauDeadline
#print axioms Erdos460.semiprime_delayed_owner
#print axioms Erdos460.semiprime_large_cofactor_deadline
#print axioms Erdos460.delayed_prime_eligible_blocker
#print axioms Erdos460.single_eligible_prime_deadline
#print axioms Erdos460.owner_cover_dual
#print axioms Erdos460.owner_cover_signed_dual
#print axioms Erdos460.owner_prime_label_card_le
#print axioms Erdos460.owner_cover_dual_signed
#print axioms erdos460_selberg_upper
#print axioms erdos460_log_upper
#print axioms reciprocalUnitSieve_log_upper
#print axioms BoundingSieve.log_le_sum_selbergTerms
#print axioms BoundingSieve.sum_inv_le_sum_selbergTerms
#print axioms BoundingSieve.mainSum_lambdaSquared_selbergWeights
EOF
lake exe cache get
lake build Finite Oscillation SieveCounts TauSieveProbe TauDeadline
lake env lean Audit.lean | tee baseline-audit.log
lake env lean TauAudit.lean | tee tau-audit.log
python3 - <<'PY'
import pathlib, re
allowed = {"propext", "Classical.choice", "Quot.sound"}
for src, log in [("Audit.lean", "baseline-audit.log"), ("TauAudit.lean", "tau-audit.log")]:
    expected = re.findall(r"^#print axioms (\S+)", pathlib.Path(src).read_text(), re.M)
    output = pathlib.Path(log).read_text()
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    assert sorted(n for n, _ in rows) == sorted(expected), output
    for n, axioms in rows:
        assert {x.strip() for x in axioms.split(",") if x.strip()} <= allowed, (n, axioms)
# Refuse any lockfile drift.
import json
p = {x["name"]: x["rev"] for x in json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]}
assert p["mathlib"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8" and p["TauCeti"] == "e0e414ce57522ba17560057ad0d7f2edab91bf0c", p
PY
