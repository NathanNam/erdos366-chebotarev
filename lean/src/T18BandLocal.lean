import T18Band

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MeasureTheory

theorem scalable (p : Nat.Primes) (f : ℝ → ℝ)
    (h : ∀ x > 0, f ((p.val:ℝ)*x) = (p.val:ℝ)*f x)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u => f u / u^2) volume a b ↔
    IntervalIntegrable (fun u => f u / u^2) volume (p.val*a) (p.val*b) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [← IntervalIntegrable.comp_mul_left_iff (a := p.val*a) (b := p.val*b) hp.ne',
      mul_div_cancel_left₀ _ hp.ne',
      mul_div_cancel_left₀ _ hp.ne']
  constructor
  · intro hh
    refine IntervalIntegrable.congr ?_ (hh.const_mul (p.val:ℝ)⁻¹)
    intro u hu
    have hu' : 0 < u := (lt_min ha hb).trans hu.1
    change (p.val:ℝ)⁻¹ * (f u / u^2) = f (p.val*u) / (p.val*u)^2
    rw [h u hu']
    field_simp
  · intro hh
    refine IntervalIntegrable.congr ?_ (hh.const_mul (p.val:ℝ))
    intro u hu
    have hu' : 0 < u := (lt_min ha hb).trans hu.1
    change (p.val:ℝ) * (f (p.val*u) / (p.val*u)^2) = f u / u^2
    rw [h u hu']
    field_simp

/-- It suffices to know integrability on a single fundamental band.
A common positive power raises any bounded positive interval above its
left endpoint, where a finite run of adjacent bands covers it. -/
theorem one_band_integrable (p : Nat.Primes) (f : ℝ → ℝ)
    (h : ∀ x > 0, f ((p.val:ℝ)*x) = (p.val:ℝ)*f x)
    (l : ℝ) (hl : 0 < l)
    (hi : IntegrableOn (fun u => f u / u^2) (Set.Ico l (p.val*l)))
    (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u => f u / u^2) (Set.Ico a b) := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hv := zero_lt_one.trans hp
  let g := fun u => f u / u^2
  have init : IntervalIntegrable g volume l (p.val*l) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le
      (le_mul_of_one_le_left hl.le hp.le)).mpr hi
  have cover (n : ℕ) : IntervalIntegrable g volume l ((p.val:ℝ)^n * l) := by
    induction n with
    | zero => rw [pow_zero,one_mul]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact init.trans ((scalable p f h _ _ hl (mul_pos (pow_pos hv n) hl)).mp ih)
  have above (x y : ℝ) (hx : l ≤ x) (hy : x ≤ y) : IntervalIntegrable g volume x y := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (y/l) hp
    have hy' := (div_lt_iff₀ hl).mp hn
    refine (cover n).mono_set ?_
    rw [Set.uIcc_of_le hy,Set.uIcc_of_le (hx.trans (hy.trans hy'.le))]
    exact Set.Icc_subset_Icc hx hy'.le
  rcases le_total b a with he|hab
  · rw [Set.Ico_eq_empty_of_le he]
    exact integrableOn_empty
  have hb := ha.trans_le hab
  have descend (n : ℕ) (hn : l ≤ (p.val:ℝ)^n*a) : IntervalIntegrable g volume a b := by
    induction n generalizing a b with
    | zero =>
      rw [pow_zero,one_mul] at hn
      exact above a b hn hab
    | succ n ih =>
      rw [pow_succ,mul_assoc] at hn
      apply (scalable p f h _ _ ha hb).mpr
      exact ih _ _ (mul_pos hv ha) (mul_le_mul_of_nonneg_left hab hv.le) (mul_pos hv hb) hn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (l/a) hp
  exact (intervalIntegrable_iff_integrableOn_Ico_of_le hab).mp
    (descend n ((div_lt_iff₀ ha).mp hn).le)

/-- Only one band of measurable aligned lists is needed for independence
of every pair of positive base bands, once the pointwise scale law holds. -/
theorem one_aligned_band {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (f : ℝ → ℝ) (h : ∀ x > 0, f ((p.val:ℝ)*x) = (p.val:ℝ)*f x)
    (l : ℝ) (hl : 0 < l) (hL : HasLists p E f l (p.val*l))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Set.Ico a (p.val*a), f u / u^2) = ∫ u in Set.Ico b (p.val*b), f u / u^2 :=
  band_independent p f h (one_band_integrable p f h l hl (aligned_integrable _ _ _ hl hL))
    a b ha hb

end
end Erdos366.Transport
