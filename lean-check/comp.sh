set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"; cd ~/build; W=~/scratch; E=$W/Solution.full.ndjson; C=$W/Challenge.full.ndjson
echo "== nanoda on Challenge, whole output"; cut -c1-600 $W/nanoda-sorry.out
echo "== nanoda on Solution, whole output"; cut -c1-600 $W/nanoda.out; cat $W/nf.json
command -v bwrap || sudo apt-get install -y -q bubblewrap >/dev/null 2>&1; command -v bwrap
echo "== comparator from exports"; lake comparator --paranoid --challenge-from-export=$C --solution-from-export=$E 2>&1 | tail -25; echo "COMP_EXIT=${PIPESTATUS[0]}"
echo "== control: Challenge as solution, must fail on sorryAx"; lake comparator --challenge-from-export=$C --solution-from-export=$C 2>&1 | tail -5; echo "COMP_CONTROL_EXIT=${PIPESTATUS[0]}"
