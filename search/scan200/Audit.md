# Weighted predecessor scan at exponent 200

The input consists of positive integers \(x,y,z\) with \(yz\) squarefree,
\[
  W=x^6y^{11}z^{16}\le 2^{200},\qquad a=x^3y^4z^5>1.
\]
Only \(b=a-1\) is tested for powerfulness. The previous supplementary region is absent. The inclusive endpoint and the exclusion of \(a=1\) apply throughout. The parameter \(x\) may share primes with \(y\) or \(z\).

[The main run](results.log) found **zero powerful predecessors** in 21,526,908,667 tests. It took 51.742 seconds with four worker threads on this system. [Progress](progress.log) gives the cumulative counts and elapsed seconds. [The second traversal](crosscheck.log) independently processed the same number of candidates in 56.958 seconds and found zero pairs. It left 1,497,519,066 long-job survivors under its different cutoff. These results support an external computation hypothesis in Lean.

## Reproduction

Run `bash recheck.sh` from the extracted directory with Python 3.8 or later, Bash and a C++17 compiler supporting unsigned 128-bit integers. The script regenerates the rows, checks both endpoints and coverage, runs positive and boundary controls, audits the modular progressions and reruns both scans. Each deterministic result must match its supplied log byte for byte. `bash recheck.sh --quick` stops after the lift audit. Compilation here used Apple Clang 21 with assertions enabled.

[The controls](controls.log) include 10,256 synthetic predecessors outside the main domain, where direct factorization and the scan agree on all 40 positive hits including repeats. The separate reverse-orientation controls recover both (8,9) and (12167,12168) in direct and sieved jobs. The power tests verify 2,000 near-limit exact squares and cubes and compare 4,000 adjacent values.

## Coverage

[rows.py](rows.py) sieves squarefree integers, filters the pairs by their gcd and obtains the largest \(x\) by an exact sixth root after integer division. [row_audit.py](row_audit.py) uses trial division, tests both \(x\) and \(x+1\) against the original inequality, enumerates all admissible pairs at \(x=1\), and checks for duplicates, omissions and extras. It [verified](coverage.log) 350,481 rows, 21,526,908,668 triples before removing \((1,1,1)\). The maximum \(x\) was 10,822,639,409.

## Rejection criterion

Write \(k=y^4z^5\). For each prime \(p\le L\) a candidate is rejected exactly when \(kx^3-1\) is divisible by \(p\) and not by \(p^2\). The cutoff satisfies \(b<(L+1)^5\). After removing all small prime powers, the residual has at most four prime factors counted with multiplicity. Its allowed exponent patterns for a powerful number are empty, (2), (3), (4) or (2,2). Thus a survivor qualifies precisely when the residual is a square or cube.

Both traversals use [roots.hpp](roots.hpp) for modular progressions. [The lift audit](lift_audit.cpp) builds its own prime list by Eratosthenes. At primes dividing \(k\) there are no roots. Otherwise the cyclic group of nonzero residues gives one root when \(p=3\) or \(p\equiv2\pmod3\). When \(p\equiv1\pmod3\), the number is three if \(k^{(p-1)/3}=1\pmod p\) and zero otherwise. The audit tests this count, distinctness and direct substitution, then checks all lifts modulo 9 at 3 or the unique lift modulo \(p^2\) where the derivative is nonzero. It [verified](lifts.log) 168,186,838 coefficient-prime cases and 168,057,623 progression records over 16,830 long rows. Each shorter job uses a prefix of the checked list.

[scan200.cpp](scan200.cpp) uses trial division to generate primes, an exact integer fifth root, direct placement of the next lifted residue modulo \(p^2\), a product \(d\) of small prime divisors per survivor, repeated gcd removal after dividing by \(d^2\), and integer Newton iteration. Its 4,658,299 direct tests and 1,541,718,624 long-job survivors receive the exact residual check if they pass the small-prime test. [crosscheck.cpp](crosscheck.cpp) changes the prime list construction, block sizes, job boundaries, cutoff to a power of two, progression counter, factor storage to linked lists and power tests to binary search. The two programs share the generated rows and modular root code, so their agreement cannot by itself validate that shared code.

## Integer widths

The identity \(W=a^2y^3z^6\) gives \(a\le2^{100}\) and \(b<2^{100}\). Row checks enforce \(x<2^{34}\), \(yz<2^{19}\) and \(z<2^{13}\), so even before checking the endpoint the coefficient \((yz)^4z\) fits in 89 bits. Coefficients and cube products use unsigned 128-bit arithmetic. The table covers \(2^{20}\) and every lifted residue is below \(2^{40}\). Products of \(k\bmod p^2\) with a cubed ordinary residue are below \(2^{100}\). For the lifted substitution the program reduces after each multiplication. All row indices, lifted progression offsets and totals fit in unsigned 64 bits. Each survivor and each intermediate nonzero product satisfies \(d^2\mid b\), so \(d<2^{50}\). The square and cube tests use 128-bit products and initial upper bounds at most \(2^{50}\) and \(2^{34}\), respectively. Both implementations check the total visited count and reject builds disabling assertions.
