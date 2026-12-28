set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"; cd ~/build; P=$(lean --print-prefix)/bin; W=~/scratch; E=$W/Solution.full.ndjson; C=$W/Challenge.full.ndjson
echo "== hashes"; sha256sum lakefile.toml comparator.json Solution.lean $E
echo "== build of the project files from zero"; rm -rf ~/build/.lake/build; lake build 2>&1 | grep -v '^trace'; echo "BUILD_EXIT=${PIPESTATUS[0]}"
echo "== corrupted export: the proof of one of our theorems is replaced by its statement"
python3 - $E $W/bad2.ndjson <<'PY'
import json, sys
src, dst = sys.argv[1:]
target = "limsup_lower_bound"
lines = open(src, encoding="utf-8").read().split("\n")
names = [json.loads(l) for l in lines if '"' + target + '"' in l and l.startswith("{")]
print("name records", names)
ids = {v for n in names for k, v in n.items() if isinstance(v, int)}
hits = [i for i, l in enumerate(lines) if '"thm"' in l and json.loads(l).get("thm", {}).get("name") in ids]
assert len(hits) == 1, hits
o = json.loads(lines[hits[0]]); o["thm"]["value"] = o["thm"]["type"]
lines[hits[0]] = json.dumps(o); open(dst, "w", encoding="utf-8").write("\n".join(lines)); print("changed line", hits[0] + 1)
PY
sed 's/Solution.full/bad2/' $W/nf.json > $W/nb2.json
r(){ n=$1; shift; "$@" > $W/$n.out 2>&1; echo "$n exit=$? | $(grep -vE '^ *$' $W/$n.out | tail -2 | tr '\n' ' ' | cut -c1-400)"; }
if [ -f $W/bad2.ndjson ]; then
r bad2-leanchecker-paranoid $P/leanchecker-paranoid --silent --from-export $W/bad2.ndjson &
r bad2-lean4lean $P/lean4lean --import $W/bad2.ndjson &
r bad2-nanoda $P/nanoda_bin $W/nb2.json &
r bad2-con-leche $P/con-leche $W/bad2.ndjson &
r bad2-con-ron $P/con-ron $W/bad2.ndjson &
wait; fi
echo "== changed statement: 1.0085 becomes 1.0084 in the challenge, the comparator must refuse"
mkdir -p $W/m; sed 's/1\.0085/1.0084/' Challenge.lean > $W/m/ChallengeB.lean; diff Challenge.lean $W/m/ChallengeB.lean | grep theorem
(cd $W/m && LEAN_PATH=$(cd ~/build && lake env printenv LEAN_PATH) $P/lean -o ChallengeB.olean ChallengeB.lean); ls -l $W/m/ChallengeB.olean
N="Quot Quot.mk Quot.lift Quot.ind Erdos573.family_lower_bound Erdos573.frequently_lower_bound Erdos573.limsup_lower_bound Erdos573.constant_gt Erdos573.cycleExtremalNumber propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
LEAN_PATH=$(lake env printenv LEAN_PATH):$W/m $P/leanexport ChallengeB -- $N > $W/ChallengeB.ndjson; echo "EXPORT_EXIT=$?"; ls -l $W/ChallengeB.ndjson
lake comparator --challenge-from-export=$W/ChallengeB.ndjson --solution-from-export=$E 2>&1 | head -5 | cut -c1-600; echo "COMP_CHANGED_EXIT=${PIPESTATUS[0]}"
echo CONTROLS_DONE
