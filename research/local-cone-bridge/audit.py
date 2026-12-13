"""Replay the pinned cone dependency and the exact local bridge."""
import os, subprocess, re, hashlib
from pathlib import Path
root=Path(__file__).resolve().parents[2]
head=subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip()
if head!=os.environ.get("EXPECTED_HEAD",head): raise SystemExit("wrong checkout")
print("exact checkout:",head,flush=True)
subprocess.run(["lean","--version"],check=True,cwd=root)
targets=[
("research/cone-witness/ConeWitness.lean","Erdos460.ConeWitness",["root_cone_lower","ramp_sum","reverse_ramp_sum","cycle_zero_cone","moments_identity","cyclic_moment_zero_free","window_shift","sliding_moment_zero_free","wheel30_moments","wheel30_eight_zero_free","cycle_zero_cone_one_sided","nested_window_rise","nested_window_period","nested_moment_zero_free"]),
("research/local-cone-bridge/LocalBridge.lean","Erdos460.LocalBridge",["local_low_cone","local_interval_lower","first_moment_counts","second_moment_counts","interval_defect_counts","nested_count_lower","rough_spec","rough_family_nested","rough_coprime_earlier","rough_count_le_greedy","same_endpoint_greedy_count","zero_plateau","every_small_fiber_has_zero","square19_local_moments","square19_greedy_shell"])]
for rel,ns,names in targets:
    p=root/rel
    print(rel,hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b",p.read_text(),re.M):
        raise SystemExit("proof admission: "+rel)
    run=subprocess.run(["lean","-DwarningAsError=true","-o",str(p.with_suffix(".olean")),str(p)],cwd=root,env=dict(os.environ,LEAN_PATH=str(root)),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
    print(run.stdout,end="",flush=True)
    if run.returncode: raise SystemExit(run.returncode)
    rows=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",run.stdout)
    expected={ns+"."+n for n in names}
    if len(rows)!=len(expected) or {n for n,_ in rows}!=expected: raise SystemExit("wrong audit names: "+rel)
    for n,a in rows:
        if not {x.strip() for x in a.split(",") if x.strip()} <= {"propext","Classical.choice","Quot.sound"}: raise SystemExit("forbidden axiom: "+n)
    print("PASS:",len(rows),"declarations; exit 0; standard axioms only",flush=True)
