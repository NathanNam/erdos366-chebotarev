import PrimeScale
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace Erdos366.MomentGate
open Real NumberField UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable (E : Type) [Field E] [NumberField E]

/-- The actual count in the previous ratio, with a real cutoff. -/
def ideals (X : ℝ) : Finset (Ideal (𝓞 E))⁰ :=
  (show {I : (Ideal (𝓞 E))⁰ | (Ideal.absNorm (I : Ideal (𝓞 E)) : ℝ) ≤ X}.Finite from
    (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 E) ⌊X⌋₊).subset
      (fun _ h => Nat.le_floor h)).toFinset

theorem mem_ideals {I : (Ideal (𝓞 E))⁰} {X : ℝ} :
    I ∈ ideals E X ↔ (Ideal.absNorm (I : Ideal (𝓞 E)) : ℝ) ≤ X := by
  simp only [ideals, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

def countAt (X : ℝ) : ℝ := (ideals E X).card

theorem ratio_eq (t : ℝ) :
    Erdos366.LogWindow.idealRatio E t = countAt E (exp t) / exp t := by
  unfold Erdos366.LogWindow.idealRatio countAt
  congr 2
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => (mem_ideals E).symm)

def logSum (X : ℝ) := ∑ I ∈ ideals E X, log (Ideal.absNorm (I : Ideal (𝓞 E)))

variable {E}

theorem positive_norm {P : Ideal (𝓞 E)} (hp : P ≠ 0) : 0 < (Ideal.absNorm P : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp)

/-- A pair (P,j) occurs once for every positive power of P dividing I. -/
def levels (I : (Ideal (𝓞 E))⁰) : Finset (Ideal (𝓞 E) × ℕ) :=
  let m := normalizedFactors (I : Ideal (𝓞 E))
  m.toFinset.biUnion fun P => (Finset.Icc 1 (m.count P)).image fun j => (P,j)

theorem mem_levels {I : (Ideal (𝓞 E))⁰} {P : Ideal (𝓞 E)} {j : ℕ} :
    (P,j) ∈ levels I ↔ Prime P ∧ 1 ≤ j ∧ P ^ j ∣ (I : Ideal (𝓞 E)) := by
  simp only [levels, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image,
    Finset.mem_Icc, Prod.mk.injEq]
  have mult (hp : Prime P) : P ^ j ∣ (I : Ideal (𝓞 E)) ↔
      j ≤ (normalizedFactors (I : Ideal (𝓞 E))).count P := by
    rw [pow_dvd_iff_le_emultiplicity,
      emultiplicity_eq_count_normalizedFactors hp.irreducible (nonZeroDivisors.coe_ne_zero I),
      normalize_eq]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨Q,hq,i,⟨hi,hi'⟩,rfl,rfl⟩
    have hp := prime_of_normalized_factor Q hq
    exact ⟨hp,hi,(mult hp).mpr hi'⟩
  · rintro ⟨hp,hj,hd⟩
    have hj' := (mult hp).mp hd
    exact ⟨P,Multiset.count_pos.mp (hj.trans hj'),j,⟨hj,hj'⟩,rfl,rfl⟩

theorem log_levels (I : (Ideal (𝓞 E))⁰) :
    log (Ideal.absNorm (I : Ideal (𝓞 E))) =
    ∑ w ∈ levels I, log (Ideal.absNorm w.1) := by
  let m := normalizedFactors (I : Ideal (𝓞 E))
  have prod : (∏ P ∈ m.toFinset, P ^ m.count P) = (I : Ideal (𝓞 E)) := by
    rw [← Finset.prod_multiset_count]
    exact Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)
  have val : (Ideal.absNorm (I : Ideal (𝓞 E)) : ℝ) =
      ∏ P ∈ m.toFinset, (Ideal.absNorm P : ℝ) ^ m.count P := by
    simpa only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] using
      congrArg (fun x => (Ideal.absNorm x : ℝ)) prod.symm
  rw [val, Real.log_prod]
  · unfold levels
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).2)]
      simp [log_pow, Nat.card_Icc, m]
    · intro A _ B _ h
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hy
      exact h (Prod.mk.inj eq).1.symm
  · intro P hp
    exact pow_ne_zero _ (positive_norm (prime_of_normalized_factor P
      (Multiset.mem_toFinset.mp hp)).ne_zero).ne'

variable (E)

/-- All prime-ideal powers which can contribute to this finite sum. -/
def powers (X : ℝ) : Finset (Ideal (𝓞 E) × ℕ) :=
  (ideals E X).biUnion levels

theorem mem_powers {X : ℝ} {P : Ideal (𝓞 E)} {j : ℕ} :
    (P,j) ∈ powers E X ↔ Prime P ∧ 1 ≤ j ∧ (Ideal.absNorm P : ℝ)^j ≤ X := by
  rw [powers, Finset.mem_biUnion]
  constructor
  · rintro ⟨I,hI,hw⟩
    obtain ⟨hp,hj,hd⟩ := mem_levels.mp hw
    have hn := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd))
    rw [map_pow] at hn
    exact ⟨hp,hj, le_trans (by exact_mod_cast hn) ((mem_ideals E).mp hI)⟩
  · rintro ⟨hp,hj,hx⟩
    let I : (Ideal (𝓞 E))⁰ :=
      ⟨P^j,mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hp.ne_zero)⟩
    refine ⟨I,(mem_ideals E).mpr ?_,mem_levels.mpr ⟨hp,hj,dvd_refl _⟩⟩
    simpa only [I,map_pow,Nat.cast_pow] using hx

theorem divisible_count (D : Ideal (𝓞 E)) (hD : D ≠ 0) (X : ℝ) :
    ((ideals E X).filter fun I : (Ideal (𝓞 E))⁰ => D ∣ (I : Ideal (𝓞 E))).card =
    (ideals E (X / Ideal.absNorm D)).card := by
  have pos := positive_norm hD
  let d : (Ideal (𝓞 E))⁰ := ⟨D,mem_nonZeroDivisors_of_ne_zero hD⟩
  have scale (I : (Ideal (𝓞 E))⁰) :
      I ∈ ideals E (X / Ideal.absNorm D) ↔ d * I ∈ ideals E X := by
    rw [mem_ideals,mem_ideals,le_div_iff₀ pos]
    change _ ↔ (Ideal.absNorm (D * (I : Ideal (𝓞 E))) : ℝ) ≤ X
    rw [map_mul,Nat.cast_mul,mul_comm]
  symm
  refine Finset.card_bij (fun I _ => d * I) (fun I hI =>
    Finset.mem_filter.mpr ⟨(scale I).mp hI,dvd_mul_right _ _⟩) ?_ ?_
  · intro I _ J _ h
    exact Subtype.ext (mul_left_cancel₀ hD (congrArg Subtype.val h))
  · intro I hi
    obtain ⟨hI,⟨Q,hQ⟩⟩ := Finset.mem_filter.mp hi
    have nz : Q ≠ 0 := by
      intro h
      exact (nonZeroDivisors.coe_ne_zero I) (hQ.trans (by rw [h,mul_zero]))
    let J : (Ideal (𝓞 E))⁰ := ⟨Q,mem_nonZeroDivisors_of_ne_zero nz⟩
    have eq : d * J = I := Subtype.ext hQ.symm
    exact ⟨J,(scale J).mpr (eq.symm ▸ hI),eq⟩

theorem level_fiber (X : ℝ) (w : Ideal (𝓞 E) × ℕ) (hw : w ∈ powers E X) :
    (∑ I ∈ ideals E X, if w ∈ levels I then log (Ideal.absNorm w.1) else 0) =
    log (Ideal.absNorm w.1) * countAt E (X / (Ideal.absNorm w.1 : ℝ)^w.2) := by
  obtain ⟨P,j⟩ := w
  obtain ⟨hp,hj,_⟩ := (mem_powers E).mp hw
  have same : (ideals E X).filter (fun I => (P,j) ∈ levels I) =
      (ideals E X).filter (fun I : (Ideal (𝓞 E))⁰ => P^j ∣ (I : Ideal (𝓞 E))) := by
    ext I
    simp only [Finset.mem_filter,mem_levels,hp,hj,true_and]
  rw [← Finset.sum_filter,same,Finset.sum_const,nsmul_eq_mul,divisible_count E _
    (pow_ne_zero _ hp.ne_zero),map_pow,Nat.cast_pow,mul_comm]
  rfl

/-- The exact finite identity, including powers of ramified prime ideals. -/
theorem ideal_identity (X : ℝ) :
    logSum E X = ∑ w ∈ powers E X,
      log (Ideal.absNorm w.1) * countAt E (X / (Ideal.absNorm w.1 : ℝ)^w.2) := by
  calc
    _ = ∑ I ∈ ideals E X, ∑ w ∈ powers E X,
          if w ∈ levels I then log (Ideal.absNorm w.1) else 0 := by
      refine Finset.sum_congr rfl fun I h => ?_
      rw [log_levels,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr]
      exact fun x hx => Finset.mem_biUnion.mpr ⟨I,h,hx⟩
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (level_fiber E X)

/-- Normalized weight of a prime power after dividing the total by exp t. -/
def weight (t : ℝ) (w : Ideal (𝓞 E) × ℕ) :=
  log (Ideal.absNorm w.1) / (Ideal.absNorm w.1 : ℝ)^w.2 *
    Erdos366.LogWindow.idealRatio E (t - log ((Ideal.absNorm w.1 : ℝ)^w.2))

theorem log_identity (t : ℝ) :
    logSum E (exp t) / exp t = ∑ w ∈ powers E (exp t), weight E t w := by
  rw [ideal_identity,Finset.sum_div]
  refine Finset.sum_congr rfl fun ⟨P,j⟩ hw => ?_
  have hp := (mem_powers E).mp hw
  have pos := pow_pos (positive_norm hp.1.ne_zero) j
  simp only [weight, ratio_eq, exp_sub, exp_log pos]
  field_simp

end
end Erdos366.MomentGate
