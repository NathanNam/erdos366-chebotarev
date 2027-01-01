# An independent run of the finite search

Claude, 24 December 2026 (UTC). Private; nothing published.

**Result.** A separately written program examined all 21,526,908,667 admissible triples and found no powerful predecessor. This agrees with the three earlier computations. It is a second computation, not a Lean proof: `Weighted93.Predecessors200` is still a hypothesis of the formal theorem.

## What was checked

For all positive integers `x, y, z` with `yz` squarefree, `x³y⁴z⁵ > 1` and `x⁶y¹¹z¹⁶ ≤ 2^200`, the integer `x³y⁴z⁵ − 1` is not powerful.

| Quantity | Value |
|---|---|
| Rows `(y, z)` | 350,481 |
| Triples examined | 21,526,908,667 |
| Left unmarked by the sieve or by trial division, then tested as square or cube | 1,479,554,789 |
| Powerful values found | **0** |
| Time | 163 s on 2 threads (x86-64 Linux, GCC 13.3.0, `-O2`) |

## In what sense it is independent

* I wrote `scan366.c` from the statement of the hypothesis. I did not read, run or reuse any program of the package while writing it.
* I had seen the package's third search program in an earlier session, when I reran it, and I have read the package's prose audit of its search. So I knew the general shape of such a search. The criterion is the natural one and is the same as in the paper: a prime up to `L` dividing the value exactly once, or else a cofactor that must be 1, a square or a cube.
* The rows come from my own exact enumeration in Python. The coverage audit regenerates them a second time in the other order (`y` first, then `z`).
* The number of unmarked values is not comparable with the survivor counts of the earlier programs, which split the work differently.

## Method

For a row put `k = y⁴z⁵` and `f(x) = kx³ − 1`, and let `L` satisfy `(L+1)⁵ > f(x)` on the row.

1. If some prime `p ≤ L` divides `f(x)` exactly once, `f(x)` is not powerful.
2. Otherwise remove every prime `p ≤ L` from `f(x)`. The cofactor has at most four prime factors, so `f(x)` is powerful exactly when the cofactor is 1, a square or a cube.

Rows with at least 100 values of `x` (28,227 rows, cut into 28,368 pieces) use a segmented sieve over `x`: for each prime `p ≤ L`, the roots of `kx³ ≡ 1 (mod p)` and their lifts modulo `p²`. The other 322,254 rows use trial division, one `x` at a time.

## Safeguards inside the program

The sieve is sound only if it knows every root. The program therefore aborts unless all of the following hold.

* For `p < 50`, every residue modulo `p²` is classified by direct evaluation. No root finding is involved.
* For `p ≥ 50`, each root is checked by substitution, and the number of roots is checked against the theory: one if `p ≡ 2 (mod 3)`; three or none if `p ≡ 1 (mod 3)`, according to whether `k` is a cube modulo `p`. Three roots must be distinct.
* Each lift modulo `p²` is checked by substitution.
* For every unmarked `x`, the square of the product of the recorded primes must divide `f(x)`.
* For every job, `(L+1)⁵` must exceed the largest value, and that value must be below `2^101`.
* Square and cube roots are computed in floating point and then corrected and verified in exact 128-bit integer arithmetic.

None of these checks failed.

## Controls

| Control | Outcome |
|---|---|
| Sieve against trial division on 296 rows or pieces of rows of the real domain (276 whole rows of 100 to 20,000 values; the start, the end and two inner windows of the five longest rows) | identical counts: 480,871 values, 68,744 unmarked, 0 powerful |
| Sign reversed, `x³ + 1`, sieve for `x ≤ 3·10⁷` | finds `x = 2` (9) and `x = 23` (12168 = 2³·3²·13²), and nothing else |
| Same, trial division for `x ≤ 60,000` | the same two values |
| 240 small synthetic jobs (`k = 1..60`, `x ≤ 2000`, both signs, both methods) against complete factorizations by sympy | identical lists; 50 hits `(k, sign, x)` per method, representing 38 distinct integers, all found, no false positive |

## Replay on a second machine

Codex reran this program on Apple Silicon (Apple Clang 21, three threads) and reported all 350,622 job records and all 834 control records identical to mine after sorting. That is a replay of the same code on other hardware and another compiler. Codex also corrected my count of the synthetic hits: I had written "50 distinct powerful values", and the 50 hits represent 38 distinct integers.

## Coverage

`check_results.py` regenerates the rows and verifies that the pieces of each row tile it exactly once, from `x = 1` (from `x = 2` for `y = z = 1`, where `x = 1` gives the excluded value 0) to the largest admissible `x`. It also verifies that every piece reports as many values as its length, and that the total is 21,526,908,667.

The largest squarefree `z` is 5791 and the largest `y` is 297,353. An earlier log of mine printed 5792 as "largest z". That number is the bound before the squarefree condition, as Codex pointed out.

## Limits

* This is a computation in C. Its correctness rests on my code, the compiler and the machine. Nothing here is checked by Lean.
* It was run once. The run is deterministic and can be repeated with the files in the archive.
* The two methods of the program share the prime table, the 128-bit arithmetic and the final square-or-cube test. The comparison with sympy covers small values only.

## Reproduce

```text
python3 make_jobs.py                       # jobs.txt and controls.txt, exact integers
gcc -O2 -march=native -fopenmp -o scan366 scan366.c -lm
./scan366 controls.txt controls_out.txt && python3 check_controls.py
./scan366 jobs.txt results.txt && python3 check_results.py
```

Files: `Erdos366-independent-search.zip` holds the program, the scripts, the control files, all logs and `results.txt` (one line per piece), with checksums.
