# Check of the Lean proof

Run on 2026-12-28 on a temporary Linux machine, for the files whose hashes are at the top of `chk.log` and `controls.log`. `python lean-check/check_hashes.py` compares them with the files in this repository. `setup.sh` installs the toolchain. The scripts use the folders of that machine. In the logs the home folder is shortened to `~` and the user name is replaced.

| Check | Script, log | Result |
| --- | --- | --- |
| `lake build` (`b5.log`: last step of an incremental build; `controls.log`: all project files from zero) | `build.sh`, `controls.sh` | exit 0; the only warnings are the four intended `sorry` in `Challenge.lean` |
| axioms of the four theorems | `check.sh`, `chk.log` | `propext`, `Classical.choice`, `Quot.sound` |
| statements and `cycleExtremalNumber`, fully elaborated, `Solution` against `Challenge` | same | identical |
| `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron` on the full export | same | all accept |
| control: the proof of `limsup_lower_bound` replaced by its statement | `controls.sh`, `controls.log` | all five checkers reject the export |
| control: `Challenge` export (`sorryAx`) | `check.sh`, `comp.sh`, `chk.log`, `comp.log` | rejected by `nanoda` and `lake comparator`, the two tested |
| control: `1.0085` changed to `1.0084` in the challenge | `controls.sh`, `controls.log` | `lake comparator` refuses: statements do not match |
| `lake comparator` from exports | `comp.sh`, `comp.log` | statement and axiom stage passes; kernel stage does not run |

`lake comparator` starts each kernel in a `bwrap` sandbox. The machine does not allow that sandbox, so every kernel there reports "rejected" after a `bwrap: loopback` error. These lines are not verdicts on the proof. The same checkers were run directly on the same export instead (`chk.log`). They are different programs, but not fully independent: `leanchecker-paranoid` belongs to Lean itself, and `con-leche` and `con-ron` treat one inductive block the same way (see the log).
