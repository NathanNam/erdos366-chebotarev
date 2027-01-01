# Hypothesis B · finite search evidence

**Three C++ traversals reported zero powerful predecessors among 21,526,908,667 triples.** These are external computations. The two-premise Lean theorem still takes Hypothesis B as an assumption. For this audit I checked the archived files and independently recounted the domain and job sizes. I did not rerun the 21.5 billion predecessor tests.

## Exact assertion

[Erdos366Paper.lean](../lean/src/Erdos366Paper.lean#L16) abbreviates [Weighted93.Predecessors200](../lean/src/FinishDirect.lean#L11).

```lean
def Predecessors200 : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Squarefree (y*z) →
    1 < x^3*y^4*z^5 → x^6*y^11*z^16 ≤ 2^200 →
    ¬ Nat.Full 2 (x^3*y^4*z^5-1)
```

Put \(k=y^4z^5\), \(a=kx^3\), \(b=a-1\) and \(W=x^6y^{11}z^{16}\). A hit would mean that [every prime dividing b has its square dividing b](../lean/src/Finish93.lean#L33). The cutoff \(W\le 2^{200}\) includes equality. Since \(W=a^2y^3z^6\), every tested \(b\) lies strictly between 0 and \(2^{100}\).

* A row fixes positive squarefree, coprime \(y,z\), exactly the condition that \(yz\) is squarefree. The programs impose no coprimality condition on \(x\).
* A row ends at the largest positive \(x\) with \(W\le 2^{200}\). All rows start at 1 except \((y,z)=(1,1)\), which starts at 2. Thus the search includes pure cubes and omits only \((1,1,1)\) from the weight-bounded squarefree domain. The two reverse-direction examples \((8,9)\) and \((12167,12168)\) are controls for \(a+1\). The production test always uses \(a-1\).

## Archived runs

| Source and recorded output | Jobs | Positive predecessors tested | Sieve survivors | Hits |
|---|---:|---:|---:|---:|
| [scan200.cpp](../search/scan200/scan200.cpp) · [run](../search/scan200/results.log) · [progress](../search/scan200/progress.log) | 351,703 | 21,526,908,667 | 1,541,718,624 | 0 |
| [crosscheck.cpp](../search/scan200/crosscheck.cpp) · [run](../search/scan200/crosscheck.log) | 351,079 | 21,526,908,667 | 1,497,519,066 | 0 |
| [third.cpp](../search/thirdscan/third.cpp) · [run](../search/thirdscan/full.log) · [controls](../search/thirdscan/test.log) | 350,622 | 21,526,908,667 | 1,526,717,781 | 0 |

The first two survivor counts concern long jobs only. Each program checks 4,658,299 further candidates directly in jobs of at most 256 entries. The first log prints that number and the [recount](../search/recount.log) recovers it for both. The third program sieves every job and strips small factors from 414,623,215 of its survivors. Different job boundaries and prime cutoffs explain why the survivor totals can differ. The three programs were developed within this project.

**Coverage.** The first two programs share [rows.py](../search/scan200/rows.py) and [roots.hpp](../search/scan200/roots.hpp). The [row audit](../search/scan200/row_audit.py) independently checks squarefreeness, duplicates, omissions, and both sides of every endpoint. Its docstring says “W=100” in error. Its executable predicate uses \(2^{200}\). The [coverage log](../search/scan200/coverage.log) records 350,481 rows and 21,526,908,668 triples before excluding \((1,1,1)\). The maxima of \(x,y,z\) are respectively 10,822,639,409, 297,353 and 5,791. The third program generates its own rows by testing \((x^3 y^5 z^8)^2 y\) and checks the endpoints using a separate four-word product. The [audit recount](../search/recount.py) iterates over squarefree products \(t=yz\), assigns every divisor of \(t\) to \(z\), and takes integer roots. It reproduces the domain and job counts without calling the search programs.

**Elimination.** Each job uses a cutoff \(L\) with \(b<(L+1)^5\). The first and third programs take the integer fifth root of the largest \(b\) in the job. The second uses the first power of two whose fifth power exceeds that maximum.

1. For primes \(p\le L\), the sieve rejects \(p\mid b\) with \(p^2\nmid b\). It locates \(kx^3\equiv1\pmod p\) and corrects for the lifts modulo \(p^2\). There are no roots when \(p\mid k\). At 3 either every lift works or none does. For other primes the derivative at a root is nonzero. The shared [lift audit](../search/scan200/lift_audit.cpp) reports [168,186,838 coefficient-prime cases](../search/scan200/lifts.log). The third implementation uses its own root solver and counts prime divisibility minus square divisibility.
2. Strip all powers of the small primes from a survivor. Its residual \(q\) has at most four prime factors counting multiplicity, since five remaining factors would give \(q\ge(L+1)^5>b\). The only powerful patterns are the empty product, \((2),(3),(4),(2,2)\). Equivalently \(q\) is a square or cube, including 1. Residue masks filter impossible powers. Integer Newton iteration with exact equality tests in programs one and three, and binary search in program two, finish the check.
3. The [first controls](../search/scan200/controls.log) include 10,256 synthetic tests and 40 positives, including repeats. The third comparison with direct factorization includes 31,749 synthetic tests and 29 positives. These tests exercise the positive path. They cannot establish correct execution on every candidate.

## What a Lean certificate would require

The earlier 107-box result covers [Thue366.NoncubeScan](../lean/src/ThueScan.lean#L9), with \(yz>1\), a noncube condition and \(6W\le7\cdot 2^{192}\). The count is 4,358,425,262 triples. Scan366.scan_of_passed proves the implication from 107 Boolean evaluations, while the evaluations themselves used `native_decide` and added trusted dependencies. That result leaves the larger domain open.

1. Prove in Lean that the exact positive domain above is covered by a finite partition. Include the pure-cube row from \(x=2\), or give it a separate proof for the full weight range. The old enumerator has smaller bounds and skips \(yz=1\). Its row checker returns false above \(530000^5\). Those bounds would need to be revised or the excess covered separately.
2. Prove rejection soundness for each block using exact arithmetic. One option is to adapt the existing soundness proofs for root coverage, removing prime powers and excluding residual powers. An alternative certificate could supply a prime dividing each predecessor exactly once, with divisibility and primality checked in Lean.
3. Discharge every block by kernel-checked computation or proof terms and assemble `Erdos366Paper.HypothesisB`. Run `#print axioms` on that proof and on the resulting theorem. To preserve the current trust boundary the list must use only `propext`, `Classical.choice` and `Quot.sound`. Hashes, counters and native evaluation alone do not meet that criterion.

## Local reproduction and integrity

All 22 original search files match the historical SHA-256 manifest. The [local manifest](../search/SHA256SUMS) also covers the new recount script and log. The original [first replay](../search/scan200/Replay.log) and [second replay](../search/scan200/CostReplay.log) are preserved. Checksums establish file identity. They cannot attest which executable produced a historical log.

From the directory containing this note, the following commands verify the files and repeat the count.

```sh
cd Erdos366-two-premise-search
shasum -a 256 -c SHA256SUMS
python3 -B recount.py
```

For an optional full rerun from that subdirectory, use Python 3.8 or later and a C++17 compiler with unsigned 128-bit integers. Keep assertions enabled. The original third run used Apple Clang 21 on arm64 macOS. Elapsed times will vary. Compare the first two output lines for the third run.

```sh
bash scan200/recheck.sh
clang++ -std=c++17 -O3 -pthread -Wall -Wextra thirdscan/third.cpp -o third-local
./third-local test
/usr/bin/time -p ./third-local 200 4
```
