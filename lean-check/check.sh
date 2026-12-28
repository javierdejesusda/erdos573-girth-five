set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"; cd ~/build; P=$(lean --print-prefix)/bin; W=~/scratch; mkdir -p $W
T="Erdos573.family_lower_bound Erdos573.frequently_lower_bound Erdos573.limsup_lower_bound Erdos573.constant_gt"
echo "== hashes"; sha256sum *.lean Erdos573Pencil/*.lean lake-manifest.json lean-toolchain
echo "== source scan (Challenge.lean has sorry by design)"
grep -rnE "sorry|admit|native_decide|^ *axiom |ofReduceBool|implemented_by|unsafe" --include=*.lean . --exclude-dir=.lake | grep -v "^./Challenge.lean"
echo "SCAN_EXIT=$? (1 = no match)"
echo "== axioms"; { echo "import Solution"; for t in $T; do echo "#print axioms $t"; done; } > $W/Ax.lean; lake env lean $W/Ax.lean; echo "AX_EXIT=$?"
echo "== control: Challenge must show sorryAx"; sed 's/Solution/Challenge/' $W/Ax.lean > $W/AxC.lean; lake env lean $W/AxC.lean
echo "== statements and the definition, fully elaborated"
for m in Solution Challenge; do { printf 'import %s\nset_option pp.all true\nset_option pp.maxSteps 1000000\nset_option pp.deepTerms true\n' $m; for t in $T; do echo "#check @$t"; done; echo "#print Erdos573.cycleExtremalNumber"; } > $W/T$m.lean
lake env lean $W/T$m.lean > $W/$m.type; echo "exit=$?"; wc -c $W/$m.type; done
cmp $W/Solution.type $W/Challenge.type && echo STATEMENTS_SAME
echo "== exports"
N="Quot Quot.mk Quot.lift Quot.ind $T Erdos573.cycleExtremalNumber propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
for m in Solution Challenge; do lake env $P/leanexport $m -- $N > $W/$m.full.ndjson & done; wait
E=$W/Solution.full.ndjson; C=$W/Challenge.full.ndjson; ls -l $E $C; sha256sum $E $C
j(){ cat <<J
{"export_file_path":"$1","permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":4}
J
}
python3 - $E $W/bad.ndjson <<'PY'
import json, sys
src, dst = sys.argv[1:]
lines = open(src, encoding="utf-8").read().split("\n")
i = [i for i, l in enumerate(lines) if l.startswith('{') and '"thm"' in l[:4000]][-1]
o = json.loads(lines[i]); t = o["thm"]; t["value"] = t["type"]
lines[i] = json.dumps(o); open(dst, "w", encoding="utf-8").write("\n".join(lines))
PY
j $E > $W/nf.json; j $C > $W/nc.json; j $W/bad.ndjson > $W/nb.json
r(){ n=$1; shift; "$@" > $W/$n.out 2>&1; echo "$n exit=$? | $(tail -2 $W/$n.out | tr '\n' ' ' | cut -c1-300)"; }
echo "== kernels on the full export"
r leanchecker-paranoid $P/leanchecker-paranoid --silent --from-export $E &
r lean4lean $P/lean4lean --import $E &
r nanoda $P/nanoda_bin $W/nf.json &
r con-leche $P/con-leche $E &
r con-ron $P/con-ron $E &
wait
echo "== controls, all must fail"
r nanoda-sorry $P/nanoda_bin $W/nc.json &
r nanoda-bad $P/nanoda_bin $W/nb.json &
r con-ron-bad $P/con-ron $W/bad.ndjson &
wait
echo "== comparator from exports (its kernel stage needs bwrap)"
lake comparator --paranoid --challenge-from-export=$C --solution-from-export=$E 2>&1 | tail -15; echo "COMP_EXIT=${PIPESTATUS[0]}"
echo "== comparator control: Challenge as solution, must fail on sorryAx"
lake comparator --challenge-from-export=$C --solution-from-export=$C 2>&1 | tail -3; echo "COMP_CONTROL_EXIT=${PIPESTATUS[0]}"
echo CHECK_DONE
