import SK183MinBall
import OAI.NumberTheory.Beal.NeutralSubstitution.Minkowski

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Real NumberField Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (Basis finrank)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
local notation "std" => Pi.basisFun K J

/-- Parallelotope in the coordinates of a local frame. -/
def inside183 (v : FinPlace K) (F : J → J → K) (w : J → ℝ) (x : J → K) : Prop :=
  ∃ c : J → K, (∀ i, v.abv (c i) ≤ exp (w i)) ∧ x = ∑ i, c i • F i

/-- A variable-dimensional local box. The only determinant hypothesis is
absolute value one at this place. We also need the converse membership
implication to carry all rows of a deficient ball into one line. -/
theorem localBox183 (v : FinPlace K) (F : J → J → K) (w : J → ℝ)
    (hd : v.abv ((std).det F) = 1) :
    ∃ g, IsGauge v.place g ∧ logDet v.place g std ≤ -∑ i, w i ∧
      ((∀ i, ∃ a : K, v.abv a = exp (w i)) → ∀ x, ∃ a : K, v.abv a = g x) ∧
      (F = ⇑std → w = 0 → g = Gauge.sup v.place) ∧
      ∀ x, g x ≤ 1 ↔ inside183 v F w x := by
  obtain ⟨b,hb⟩ := exists_basis_det std (x := F) (by
    intro h
    rw [h, map_zero] at hd
    exact zero_ne_one hd)
  let g (x : J → K) := ⨆ i, exp (-w i) * v.abv (b.repr x i)
  have hs : IsSeminorm v.place g :=
    isSeminorm_iSup (fun i =>
      ((isSeminorm_abv v.place).comp (b.coord i)).scale (exp_pos _).le)
      (fun _ => (Set.finite_range _).bddAbove)
  have hl x i : v.abv (b.repr x i) ≤ exp (w i) * g x := by
    rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
    exact le_ciSup (f := fun i => exp (-w i) * v.abv (b.repr x i))
      (Set.finite_range _).bddAbove i
  obtain ⟨c,hc⟩ := exists_exp_upper (exp ∘ w)
  have hg : IsGauge v.place g := isGauge_of_basis hs b c fun x i =>
    (hl x i).trans (mul_le_mul_of_nonneg_right (hc i) (hs.nonneg x))
  refine ⟨g,hg,?_,?_,?_,?_⟩
  · have he : abv v.place ((std).det b) = 1 := by rw [hb]; exact hd
    have h := hg.logDet_change std b
    rw [he, log_one, add_zero] at h
    rw [← h, ← Finset.sum_neg_distrib]
    refine hg.logDet_le_of_basis b _ fun i => ciSup_le fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h, (exp_pos _).le]
  · intro e x
    choose a ha using e
    simpa [Gauge.sup, g, ha, exp_neg] using
      sup_mem_value v.place (fun i => (a i)⁻¹ * b.repr x i)
  · intro hf hw
    have hb' : b = std := DFunLike.coe_injective (hb.trans hf)
    funext x
    simp [g, hb', hw, Gauge.sup]
  · intro x
    constructor
    · intro hx
      exact ⟨_, fun i => (hl x i).trans (mul_le_of_le_one_right (exp_pos _).le hx),
        by rw [← hb, b.sum_repr]⟩
    · rintro ⟨a,ha,rfl⟩
      refine ciSup_le fun i => ?_
      have he : b.repr (∑ j, a j • F j) i = a i := by
        rw [← hb]
        simp [map_sum,Finsupp.finsetSum_apply,Finsupp.single_apply]
      rw [he,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
      exact ha i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inside183
#print axioms Erdos366.Skeleton.Neutral.localBox183
