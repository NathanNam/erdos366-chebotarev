import R18Source

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory

/-- Positive oriented intervals can have either ordering of their endpoints.
The scale factor in the cost cancels the change in du/u². -/
theorem scale_interval (p : Nat.Primes) (f : ℝ → ℝ)
    (h : ∀ x > 0, f ((p.val:ℝ)*x) = (p.val:ℝ)*f x)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ u in a..b, f u / u^2) = ∫ u in (p.val*a)..(p.val*b), f u / u^2 := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  let g := fun u => f u / u^2
  trans ∫ u in a..b, (p.val:ℝ) * g (p.val*u)
  · apply intervalIntegral.integral_congr
    intro u hu
    have hu' : 0 < u := (lt_min ha hb).trans_le hu.1
    change f u / u^2 = (p.val:ℝ) * (f (p.val*u) / (p.val*u)^2)
    rw [h u hu']
    field_simp
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g hp.ne',
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- Independence of the base band for any two positive left endpoints.
In particular no integer-power relation between the endpoints is required. -/
theorem band_independent (p : Nat.Primes) (f : ℝ → ℝ)
    (h : ∀ x > 0, f ((p.val:ℝ)*x) = (p.val:ℝ)*f x)
    (hi : ∀ a b : ℝ, 0 < a → IntegrableOn (fun u => f u / u^2) (Set.Ico a b))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Set.Ico a (p.val*a), f u / u^2) = ∫ u in Set.Ico b (p.val*b), f u / u^2 := by
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_le
  have hv : 0 < (p.val:ℝ) := zero_lt_one.trans_le hp
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      IntervalIntegrable (fun u => f u / u^2) volume x y := by
    rcases le_total x y with e|e
    · exact (intervalIntegrable_iff_integrableOn_Ico_of_le e).mpr (hi x y hx)
    · exact ((intervalIntegrable_iff_integrableOn_Ico_of_le e).mpr (hi y x hy)).symm
  have ha' := mul_pos hv ha
  have hb' := mul_pos hv hb
  have left := intervalIntegral.integral_add_adjacent_intervals
    (aux _ _ ha ha') (aux _ _ ha' hb')
  have right := intervalIntegral.integral_add_adjacent_intervals
    (aux _ _ ha hb) (aux _ _ hb hb')
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_mul_of_one_le_left ha.le hp),
    ← intervalIntegral.integral_of_le (le_mul_of_one_le_left hb.le hp)]
  linarith only [left, right, scale_interval p f h a b ha hb]

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- The finite family and the measurable selector may change from one
bounded interval to the next. Each list carries its own actual rows. -/
inductive HasLists (p : Nat.Primes) (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (f : ℝ → ℝ) (a b : ℝ) : Prop
  | selected {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
      (L : J → Split.Block p E) (w : ∀ j, Fin (L j).m → ℝ)
      (g : ℝ → J) (hg : Measurable g)
      (eq : ∀ u ∈ Set.Ico a b, f u = Split.localValue (L (g u)) (w (g u)) u)

theorem aligned_integrable (f : ℝ → ℝ) (a b : ℝ) (ha : 0 < a)
    (h : HasLists p E f a b) : IntegrableOn (fun u => f u / u^2) (Set.Ico a b) := by
  cases h with
  | selected L w g hg eq =>
    have hi := Split.band_integrable a b ha g hg (fun j => Split.localValue (L j) (w j))
      (fun j => Split.local_continuous _ _) 2
    exact hi.congr_fun (fun u hu => congrArg (fun y => y / u^2) (eq u hu).symm) measurableSet_Ico

theorem aligned_band (f : ℝ → ℝ)
    (h : ∀ x > 0, f ((p.val:ℝ)*x) = (p.val:ℝ)*f x)
    (hl : ∀ a b : ℝ, 0 < a → HasLists p E f a b)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Set.Ico a (p.val*a), f u / u^2) = ∫ u in Set.Ico b (p.val*b), f u / u^2 :=
  band_independent p f h (fun x y hx => aligned_integrable f x y hx (hl x y hx)) a b ha hb

end
end Erdos366.Transport
