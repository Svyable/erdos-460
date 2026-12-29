set -euo pipefail
for f in AcquisitionFixedPoint ForcedDescent Threshold Hybrid Supply; do
  lean -j2 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
sed -e '/^import PrimeTail/d' Blind.lean > Body
(cat PrimeTail.lean; echo end; cat Body; echo end; grep -v "^import PrimeTail" Ceiling.lean) > Candidate.lean
lean -j2 -DwarningAsError=true -o Candidate.olean Candidate.lean
leanchecker --verbose Candidate
echo "import Candidate" > Check460.lean
echo "#print axioms Erdos460.WheelTest.blind" >> Check460.lean
lean Check460.lean
