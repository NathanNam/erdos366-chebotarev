# What Lean proves about Erdős #366

**Statement audit of `Erdos366.Skeleton.Neutral.upward2Spectral1894`**  
The conclusion is that no positive powerful integer has a cube-full successor. The implication assumes two propositions. One gives two estimates for the distribution of primes. The other excludes powerful predecessors in an explicitly bounded family. Neither premise is proved by this implication.

[SK1894End.lean L31–34](../lean/src/SK1894End.lean#L31)

```lean
theorem upward2Spectral1894 :
    Spectral96 → Erdos366Paper.HypothesisB → Erdos366Paper.NoSolution := by
  intro hd scan
  exact upward3Frame1492 (remainingSpectral1894 hd) (oldStages_of_density hd) scan
```

The same `hd` supplies the split primes through `remainingSpectral1894` and the stage estimate through `oldStages_of_density`. The argument `scan` supplies the finite exclusion. The printed type and proof can be checked against [the three theorems in SK1894End](../lean/src/SK1894End.lean#L25).

**Check by eye.** The logical order is “if the estimates hold, then if the exclusion holds, there is no solution.” The goal has no search cutoff. A check that the theorem depends only on Lean's standard axioms does not discharge its two explicit premises.

The Lean blocks below reproduce the source lines in their original namespaces and section contexts. The translations expand each project definition down to standard arithmetic, finite-place and real-analysis terms. Source links are relative to this repository where the file is included. Line references for the project use the local source copies, including the round 245 snapshot for the shared definitions. The excerpts reproduce declarations in context and do not constitute a standalone Lean module.

## 1. Conclusion

### `Erdos366Paper.NoSolution`

[Erdos366Paper.lean L22](../lean/src/Erdos366Paper.lean#L22)

```lean
abbrev NoSolution : Prop := ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1)
```

For every integer \(n\ge 1\), at least one of the following must occur.

- A rational prime divides \(n\) but its square does not divide \(n\).
- A rational prime divides \(n+1\) but its cube does not divide \(n+1\).

This is the expansion of the negated existence claim. There is no requirement that either number be a perfect power.

**Check by eye.** The order matters. The powerful number is the smaller member, and the cube-full number is its successor. The converse ordering is a different problem. Check that the intended lower endpoint is positive \(n\), including \(n=1\).

### `Nat.Full`

[Finish93.lean L32–33](../lean/src/Finish93.lean#L32)

```lean
namespace Nat
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
```

For \(n>0\), every *distinct* prime \(p\) dividing \(n\) must satisfy \(p^k\mid n\). Equivalently each nonzero prime exponent is at least \(k\). This requires \(k=2\) for powerful and \(k=3\) for cube-full. Here is the underlying membership test in Mathlib.

[PrimeFin.lean L41–42](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Nat/PrimeFin.lean#L41)

```lean
@[simp, grind =] lemma mem_primeFactors : p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0 := by
  simp_rw [← toFinset_factors, List.mem_toFinset, mem_primeFactorsList']
```

The test gives an empty prime set for 0 and 1, so `Nat.Full k 0` and `Nat.Full k 1` are both vacuously true. Positivity rules out 0 in the conclusion. When \(n=1\), the prime 2 divides \(n+1\) but \(2^3\) does not.

**Check by eye.** The quantifier is over the prime divisors of the given integer, and the comparison is “at least.” The project also contains `OAI.NumberTheory.Beal.Full`. The declaration used in this theorem is explicitly `Nat.Full`.

## 2. Finite premise

### `Erdos366Paper.HypothesisB` and `Weighted93.Predecessors200`

[Erdos366Paper.lean L16](../lean/src/Erdos366Paper.lean#L16)

```lean
abbrev HypothesisB : Prop := Weighted93.Predecessors200
```

[FinishDirect.lean L11–14](../lean/src/FinishDirect.lean#L11)

```lean
def Predecessors200 : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Squarefree (y*z) →
    1 < x^3*y^4*z^5 → x^6*y^11*z^16 ≤ 2^200 →
    ¬ Nat.Full 2 (x^3*y^4*z^5-1)
```

[Basic.lean L42–43](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Squarefree/Basic.lean#L42)

```lean
def Squarefree [Monoid R] (r : R) : Prop :=
  ∀ x : R, x * x ∣ r → IsUnit x
```

For every triple of positive integers \(x,y,z\), put \(a=x^3y^4z^5\). Require that no prime square divides \(yz\), that \(a>1\), and that
\[
x^6y^{11}z^{16}\le 2^{200}.
\]
The premise asserts that **some rational prime \(p\) divides \(a-1\) with \(p^2\nmid a-1\)** for every such triple. The monoid definition of squarefreeness says that any integer whose square divides the product is a unit. The only unit of the natural numbers is 1.

**Check by eye.**

- The condition on \(yz\) requires squarefree \(y,z\) with no shared prime. The integer \(x\) may share factors with either. Values equal to 1 are allowed.
- The cutoff is inclusive and applies to the second monomial. A search bounded by \(a\), \(a-1\) or the individual variables alone would need a separate coverage argument.
- Lean's natural subtraction agrees with ordinary subtraction because \(a>1\). The test concerns \(a-1\), leaving the opposite orientation outside this premise.
- Compare the enumerator, filters, integer operations and completion log with this exact conjunction. The Lean proposition contains no code-execution assertion or imported numerical count.

## 3. Prime-distribution premise

### `Erdos366.Skeleton.Prime.Spectral96`

[SK139Prime.lean L55–59](../lean/src/SK139Prime.lean#L55)

```lean
def Spectral96 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
    (∀ φ : F →+* ℂ, ¬ ComplexEmbedding.IsReal φ) → 1 < Module.finrank ℚ F →
    ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ S : Finset (Gal(F/ℚ)), S = Finset.univ ∨ S.card = 1 → Estimates S c C₁ C₂
```

For **every** number field \(F\) represented in Lean's `Type` universe, finite Galois over \(\mathbb Q\), of degree \(d=[F:\mathbb Q]>1\), with no embedding into the reals, choose positive real constants \(c,C_1,C_2\). They must work simultaneously for every allowed subset \(S\) of \(G=\operatorname{Gal}(F/\mathbb Q)\). The choices are \(S=G\) and every singleton \(S=\{\sigma\}\) with \(\sigma\in G\).

A number field here is a characteristic-zero field finite-dimensional over \(\mathbb Q\). Galois means normal and separable. Each ring homomorphism into \(\mathbb C\) is a unital field embedding. The formal “real” test is fixedness under complex conjugation, equivalent to having image in \(\mathbb R\). See [NumberField](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/NumberField/Basic.lean#L45), [IsGalois](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/FieldTheory/Galois/Basic.lean#L57) and [ComplexEmbedding.IsReal](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean#L211).

**Check by eye.** The field comes before the constants. The constants come before \(S\), \(x\) and \(J\). The estimates need no field-uniform constants and assert no formula for computing them. Singletons include automorphisms that are not central. The variant `Windows96` quantifies over more fields and more subsets. The endpoint assumes the stated specialization.

### `Estimates` with both prime sums expanded

In `SK139Prime`, `E` is an implicit field with instances `[Field E] [NumberField E]`. In this application it is the field \(F\) above.

[SK139Prime.lean L38–45](../lean/src/SK139Prime.lean#L38)

```lean
def Estimates (S : Finset (Gal(E/ℚ))) (c C₁ C₂ : ℝ) : Prop :=
  (∀ x : ℝ, 2 ≤ x →
    |logSum S x - ((S.card : ℝ) / Module.finrank ℚ E) * x| ≤
      C₁ * (x * exp (-c * √(log x)))) ∧
  (∀ J : Set ℝ, J.Nonempty → Set.OrdConnected J → BddBelow J → BddAbove J →
    2 ≤ sInf J →
    |intervalSum S J - ((S.card : ℝ) / Module.finrank ℚ E) * (∫ t in J, (1 : ℝ) / t)| ≤
      C₂ * exp (-c * √(log (sInf J))))
```

Write \(p\) for an ordinary rational prime. Write \(\mathfrak p\mid p\) for each nonzero prime ideal of \(\mathcal O_F\) above it, of ramification index \(e_{\mathfrak p}\) and residue degree \(f_{\mathfrak p}\). In the two sums below the condition “unramified” means \(e_{\mathfrak p}=1\) for **every** such ideal. At each of them \(\sigma_{\mathfrak p}\) is the unique automorphism satisfying \(\sigma_{\mathfrak p}(u)\equiv u^p\bmod\mathfrak p\) for every algebraic integer \(u\) in \(F\). This description applies at unramified primes. The displayed \(\log\) is the natural logarithm.

For every real \(x\ge2\), the first required estimate is
\[
\left|
  \sum_{\substack{p\le x\\p\ {\rm unramified}}}
  \sum_{\substack{\mathfrak p\mid p\\\sigma_{\mathfrak p}\in S}}
       \frac{e_{\mathfrak p} f_{\mathfrak p}}{d}\log p
  -\frac{|S|}{d}x
\right|\le C_1 x\exp(-c\sqrt{\log x}).
\]

For every nonempty bounded real interval \(J\) with \(A=\inf J\ge2\) and \(B=\sup J\), the second required estimate is
\[
\left|
  \sum_{\substack{p\in J\\p\ {\rm unramified}}}
  \sum_{\substack{\mathfrak p\mid p\\\sigma_{\mathfrak p}\in S}}
       \frac{e_{\mathfrak p} f_{\mathfrak p}}{d}\frac{\log p}{p}
  -\frac{|S|}{d}\log(B/A)
\right|\le C_2\exp(-c\sqrt{\log A}).
\]
The set integral in Lean uses Lebesgue measure on \(\mathbb R\). On this positive interval it is \(\int_A^B dt/t=\log(B/A)\). The interval may have either endpoint open or closed, and can be a singleton. [OrdConnected](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Order/Interval/Set/Defs.lean#L87) requires that every point between two members is also a member.

**Check by eye.** Both bounds are required, with the same \(c>0\). The first starts at 2. The second has no factor \(A\), \(B\) or interval length in the error. In both, the main coefficient is \(|S|/d\), hence 1 for the whole group and \(1/d\) for a singleton. Check these conventions against Windows 9.6, lines 8406–8428 and the separately justified published estimate.

### `logSum`

[SK139Prime.lean L28–29](../lean/src/SK139Prime.lean#L28)

```lean
def logSum (S : Finset (Gal(E/ℚ))) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (⌊x⌋₊+1) with Nat.Prime p, coefficient S p * log p
```

The natural-number floor and `Finset.range` produce \(0,\ldots,\lfloor x\rfloor\). The primality filter retains exactly rational primes \(p\le x\). Each summand is its coefficient times \(\log p\).

**Check by eye.** A prime at \(x\) contributes. Composite prime powers do not. An estimate for an unweighted count, for prime ideals counted by norm, or for a sum including prime powers needs a conversion.

### `intervalSum`

[SK139Prime.lean L32–34](../lean/src/SK139Prime.lean#L32)

```lean
def intervalSum (S : Finset (Gal(E/ℚ))) (J : Set ℝ) : ℝ :=
  ∑ p ∈ Finset.range (⌊sSup J⌋₊+1) with Nat.Prime p ∧ (p : ℝ) ∈ J,
    coefficient S p * (log p / p)
```

Enumeration ends at the natural floor of \(B\). The filter checks primality and exact membership of the real number \(p\) in \(J\). The summand is its coefficient times \((\log p)/p\).

**Check by eye.** The prime sum sees the endpoints even though the integral ignores changes at a single point. For \(J=\{p\}\) the main term is zero but the prime contribution can be positive. A proof only for intervals of the form \((A,B]\) must account for the others.

### `coefficient`

[SK139Prime.lean L21–25](../lean/src/SK139Prime.lean#L21)

```lean
def coefficient (S : Finset (Gal(E/ℚ))) (p : ℕ) : ℝ :=
  if ∀ v : FinPlace E, v.resPrime.val = p → v.e = 1 then
    ∑ v ∈ (FinPlace.finite_resPrime E p).toFinset,
      if frob v ∈ S then (v.deg : ℝ) / Module.finrank ℚ E else 0
  else 0
```

If one place over \(p\) has ramification index different from 1, the entire coefficient is zero. Otherwise sum \(e_{\mathfrak p}f_{\mathfrak p}/d\) over all places above \(p\) whose chosen Frobenius is in \(S\). The fibers are finite sets with no repeated ideals. A nonprime integer has empty fiber and contributes zero even before the prime filters.

The representation of those places is specified by the following source lines. In these snippets `K` denotes a number field.

[Defs.lean L42](../lean/src/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L42)

```lean
abbrev FinPlace := HeightOneSpectrum (𝓞 K)
```

[Defs.lean L57–58](../lean/src/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L57)

```lean
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
```

[Defs.lean L78–83](../lean/src/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L78)

```lean
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f
```

- `FinPlace K` represents a nonzero prime ideal of the ring of integers. Its rational prime is the positive norm of its contraction to \(\mathbb Z\), namely \(p\). See [HeightOneSpectrum](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean#L493) and [finite_resPrime](../lean/src/OAI/NumberTheory/Transcendence/Arith/Place/Value.lean#L417).
- [Ramification index](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/RamificationInertia/Ramification.lean#L52) is the module length of the localization at \(\mathfrak p\) modulo the extended ideal \((p)\). [Residue degree](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/RamificationInertia/Inertia.lean#L44) is the residue field dimension over \(\mathbb F_p\). Their product is the local degree \([F_{\mathfrak p}:\mathbb Q_p]\), also identified by [PPlace.finrank](../lean/src/OAI/NumberTheory/Transcendence/Arith/Place/Padic.lean#L327).
- The local weights over any fixed rational prime sum to 1 before applying the guard and the membership test. See [sum_weights](../lean/src/Degrees.lean#L81). For the full group the coefficient is therefore 1 at each unramified prime and zero at each ramified prime.

For a singleton, the project already proves the precise class conversion.

[SK163Balance.lean L33–43](../lean/src/SK163Balance.lean#L33)

```lean
theorem old_coefficient_class (σ : Gal(E/ℚ)) (p : Nat.Primes) :
    coefficient {σ} p.val =
      if oldClassPrime σ p.val then 1 / ((oldClass σ).card : ℝ) else 0 := by
  by_cases hu : ∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1
  · apply mul_left_cancel₀ (oldClass_pos σ).ne'
    rw [old_class_mass σ p hu]
    split
    · rw [mul_one_div,div_self (oldClass_pos σ).ne']
    · rw [mul_zero]
  · have h : ¬oldClassPrime σ p.val := fun hm => hu hm.2.1
    rw [coefficient,ite_eq_right hu,ite_eq_right h]
```

Here `oldClass σ` is the conjugacy class of \(\sigma\) and `oldClassPrime σ p.val` requires primality, no ramification at any place over the prime, and a place with Frobenius conjugate to \(\sigma\). See [SK163Class, lines 16–31](../lean/src/SK163Class.lean#L16). A matching class of size \(h\) gives a singleton weight \(1/h\). Otherwise it gives zero.

**Check by eye.** The sum runs over all places over the rational prime, with the denominator equal to the global degree. Distinguish membership of a chosen automorphism from membership of its whole conjugacy class. A raw indicator for a class of size \(h>1\) overcounts the singleton by a factor of \(h\).

### `OAI.NumberTheory.Beal.frob`

[Frobenius.lean L15–19](../lean/src/OAI/NumberTheory/Beal/Frobenius.lean#L15)

```lean
variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- Choice of arithmetic Frobenius (arbitrary if there is none). -/
def frob : Gal(K/ℚ) := Classical.epsilon fun σ =>
  ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1
```

For a finite place \(v\) above \(p\), `Classical.epsilon` selects an automorphism whose difference \(\sigma(u)-u^p\) has \(v\)-absolute value strictly less than 1 for every \(u\in\mathcal O_K\), when one exists. The absolute value is the Mathlib finite-place absolute value raised to the reciprocal of the local degree. For integral differences the test means membership in the prime ideal. See [abv](../lean/src/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L110) and [abv_lt_one_iff](../lean/src/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L244).

The choice operator alone would allow an arbitrary value if no lift existed. [frob_spec](../lean/src/OAI/NumberTheory/Beal/Frobenius.lean#L21) supplies the congruence for a Galois field. The project identifies the lift as arithmetic Frobenius and proves uniqueness and conjugation covariance at unramified places in [SK163Frob, lines 16–39](../lean/src/SK163Frob.lean#L16). Any ambiguity at ramified places disappears because their rational prime has coefficient zero.

**Check by eye.** Compare the \(p\)-power action with the convention of the source being cited. An inverse convention switches the labels to their inverses. The exponent is the rational prime \(p\), even when the residue field has \(p^{f_{\mathfrak p}}\) elements. The theorem is a conditional mathematical implication, with no algorithm for choosing or computing Frobenius required.
