# Replaying the finite search for Hypothesis B

**Three C++17 scans cover 21,526,908,667 positive predecessors. Each returns zero hits.** These are external computations. They are evidence for `Weighted93.Predecessors200`, a premise of the Lean theorem. No full Lean certificate is included.

For positive integers x, y and z require squarefree yz, a = x³y⁴z⁵ > 1 and x⁶y¹¹z¹⁶ ≤ 2²⁰⁰. The program checks whether every prime dividing a − 1 has its square dividing a − 1. A hit would violate the premise. It is valid for x to share factors with y or z. There are 350,481 rows and 21,526,908,668 triples before excluding (1,1,1). The equality endpoint is included.

## Compiler and run records

| Evidence | Compiler and settings |
|---|---|
| Original scan200 and crosscheck | [Audit](scan200/Audit.md) records Apple Clang 21, C++17 with assertions. The archived script uses `CXX` or `c++`. No exact historical patch, build number or shell transcript was found for the first two executables. |
| Original third scan | [Third scan note](thirdscan/README.md) records Apple Clang 21.0.0 on arm64 macOS with assertions, native CPU tuning and four threads. The timed command was `/usr/bin/time -p ./third 200 4` after `./third test`. |
| New verification of all three | Apple clang version 21.0.0 (clang-2100.1.1.101), target arm64-apple-darwin25.2.0. Python 3.14.0. The [new log](verification.log) records commands, tool versions, checks, timings and deterministic results. All three deterministic outputs matched the archived logs byte for byte. The timing lines for the third scan were excluded from the comparison. |

Use Bash, Python 3.8 or later, a C++17 compiler with unsigned 128-bit integers, and shasum. Keep assertions enabled. The third command below uses the original arm64 native tuning option. On other processors it may be necessary to adjust that option. The first two programs use the supplied row file. The third generates its own rows.

## Exact verification commands

Start a Bash shell in this directory. These are the commands used for the new verification. The shell's combined stdout and stderr were kept in `verification.log`. Each run creates a new sibling directory for row data, compiled programs and transient results. It never overwrites the archived outputs. A time measurement is not a deterministic test result.

```bash
#!/bin/bash
set -euo pipefail
set -C
set -x
clang++ --version | head -n 2
python3 --version
shasum -a 256 -c SHA256SUMS
run="$(mktemp -d "../scan-replay.XXXXXXXX")"
python3 -B recount.py > "$run/recount.log"
cmp "$run/recount.log" recount.log
cat "$run/recount.log"
python3 -B scan200/rows.py > "$run/rows.txt"
shasum -a 256 "$run/rows.txt"
python3 -B scan200/row_audit.py "$run/rows.txt" > "$run/coverage.log"
cmp "$run/coverage.log" scan200/coverage.log
cat "$run/coverage.log"
for program in controls lift_audit scan200 crosscheck; do
  clang++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread "scan200/$program.cpp" -o "$run/$program"
  time -p "$run/$program" < "$run/rows.txt" > "$run/$program.log"
  case "$program" in
    scan200) expected=results ;;
    lift_audit) expected=lifts ;;
    *) expected="$program" ;;
  esac
  cmp "$run/$program.log" "scan200/$expected.log"
  cat "$run/$program.log"
done
clang++ -std=c++17 -O3 -mcpu=native -pthread -Wall -Wextra thirdscan/third.cpp -o "$run/third"
"$run/third" test > "$run/test.log"
cmp "$run/test.log" thirdscan/test.log
cat "$run/test.log"
time -p "$run/third" 200 4 > "$run/full.log"
head -n 2 thirdscan/full.log > "$run/expected-third.log"
cmp "$run/full.log" "$run/expected-third.log"
cat "$run/full.log"
echo "PASS All deterministic outputs match the archived search results."
```

The SHA-256 of the historical generated rows is `b412196983b4c48b12df1ffb31dbc09760b0e57e7b52df7cc6b4603384dead1f`. To use the original first two scans’ replay script directly, the command is `bash scan200/recheck.sh`. The option `--quick` ends after the modular lift audit without running either full sieve.

## What to compare

| Program | Data | Checks |
|---|---|---|
| [rows.py](scan200/rows.py) and [row_audit.py](scan200/row_audit.py) | [coverage](scan200/coverage.log) | The audit checks every row endpoint and coverage. The old `W=100` docstring in `row_audit.py` is stale. Its executable predicate uses `2**200`. |
| [controls.cpp](scan200/controls.cpp), [lift_audit.cpp](scan200/lift_audit.cpp), [roots.hpp](scan200/roots.hpp) | [controls](scan200/controls.log), [lifts](scan200/lifts.log), [quick](scan200/quick.log) | Includes planted positive hits and checks on 168,057,623 lifts. Examples with a + 1 are controls only. |
| [scan200.cpp](scan200/scan200.cpp) | [results](scan200/results.log), [progress](scan200/progress.log) | 351,703 jobs. 1,541,718,624 survivors in long jobs plus 4,658,299 direct tests. |
| [crosscheck.cpp](scan200/crosscheck.cpp) | [crosscheck](scan200/crosscheck.log) | 351,079 jobs. 1,497,519,066 survivors in long jobs plus 4,658,299 direct tests. |
| [third.cpp](thirdscan/third.cpp) | [test](thirdscan/test.log), [full](thirdscan/full.log) | 350,622 jobs. 1,526,717,781 survivors across all jobs. Check the first two lines of full.log. The final three lines measure runtime. |
| [recount.py](recount.py) | [recount](recount.log) | Independent domain size and job totals only. It does not sieve or test powerfulness. |

[Replay.log](scan200/Replay.log) and [CostReplay.log](scan200/CostReplay.log) preserve the initial combined reruns. The [original SHA256SUMS](SHA256SUMS) is unchanged and covers the 24 pre-existing files. Run `shasum -a 256 -c SHA256SUMS.all` to include the original manifest, this README and the new verification log as well. Generated binaries and row data are reproducible outside this directory.

For a Lean certificate, a checker must prove the correspondence with the input triples, complete coverage without gaps, and the soundness of every rejection. It must also verify the necessary divisibility witnesses or equivalent exact tests, with justified arithmetic ranges. Job counts and checksums cannot replace these proofs.
