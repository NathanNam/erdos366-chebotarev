# Finite predecessor scan for Erdős 366

This is a separate C++17 implementation of the computational assertion `Weighted93.Predecessors200`. It reads no external tables, rows, headers from the project, or earlier scan programs. It is an internal computational check, separate from the Lean proofs.

The four-thread run found **zero powerful predecessors** among 21,526,908,667 triples in 350,481 rows. It excludes only the stated finite domain.

## Reproduce

On arm64 macOS with Apple Clang 21.0.0, leaving assertions enabled, run

```sh
clang++ -std=c++17 -O3 -mcpu=native -pthread -Wall -Wextra third.cpp -o third
./third test
/usr/bin/time -p ./third 200 4
```

The outputs are in [test.log](test.log) and [full.log](full.log). Timings vary. The scan takes a bit bound from 6 through 200 and a thread count from 1 through 16. A hit prints its triple and gives a nonzero exit status.

## Coverage

For positive x, y, z, set c = y⁴z⁵ and a = cx³ > 1. The program generates squarefree y and z with gcd(y,z) = 1. It doubles and bisects to find the last x with (x³y⁵z⁸)²y ≤ 2²⁰⁰ using integer limbs. The case x = y = z = 1 is omitted. The control independently checks every row and endpoint by trial squarefreeness of yz and direct multiplication of 33 factors in four 64-bit words. Bounds y < 2¹⁹ and z < 2¹³ suffice.

## Sieve and final test

Each job uses L = floor((max a − 1)^(1/5)), computed by integer bisection. Since a ≤ 2¹⁰⁰, L < 2²⁰. For primes p ≤ L we solve cr³ = 1 modulo p. Small primes use inverse-cube tables. For larger primes write p − 1 = 3ᵏm with 3 coprime to m. Start at r = cᵉ with 3e ≡ −1 modulo m. Then cr³ lies in the subgroup of order 3ᵏ. Multiplying r successively by a generator of that subgroup tests every cube correction. Multiplication by cube roots of unity lists all solutions.

Each root contributes one to the counter for x ≡ r modulo p. Subtract one where p² divides a − 1. For p ≠ 3 these places are x ≡ r + pt modulo p² with 3t ≡ −r(cr³ − 1)/p modulo p. At p = 3 either the entire progression lifts or none does. A byte suffices since a − 1 has fewer than 100 distinct prime factors.

A positive counter witnesses a prime dividing exactly once. For every remaining triple, strip all powers of primes through L. The residual has at most four prime factors with multiplicity since (L + 1)⁵ > a − 1. It is powerful precisely when it is 1, a square or a cube. Residue filters precede exact integer Newton iteration and equality checks.

Controls include direct trial factorization of 31,749 synthetic inputs with 29 positives, direct enumeration at 72 bits, planted roots at every sieve prime, 188 powerful mixed-power examples, and integer boundary checks.
