import SK775End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Real Finset
set_option maxHeartbeats 2100000

theorem exponential776 {δ d b : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hb : d*b = δ) :
    exp (1-b) / d ≤ 1 / δ := by
  have h : b ≤ exp (b-1) := by linarith only [add_one_le_exp (b-1)]
  rw [show 1-b = -(b-1) by ring, exp_neg,inv_eq_one_div,div_div]
  exact one_div_le_one_div_of_le hδ (by rw [← hb,mul_comm (exp _) d]; exact mul_le_mul_of_nonneg_left h hd.le)

variable {D : Type} [LinearOrder D] [Fintype D] (x : D → ℝ)

theorem totals776 (hx : Monotone x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : D → ℝ, (∀ i, 0 < d i) ∧
      (∑ i, d i) ≤ (Fintype.card D : ℝ) * δ ∧
      (∑ i, ∑ j, d i * d j / (|x j - x i| + span775 d i j)) = (Fintype.card D : ℝ) * δ ∧
      (∑ i, exp (1 - pressure775 x d i)/d i) ≤ (Fintype.card D : ℝ) / δ := by
  obtain ⟨d,hd,h⟩ := simultaneous775 x hx hδ
  refine ⟨d,fun i => (hd i).1,?_,?_,?_⟩
  · simpa using (sum_le_sum (s:=univ) (fun i _ => (hd i).2))
  · have hp (i : D) : ∑ j, d i * d j / (|x j - x i| + span775 d i j) = δ := by
      rw [← h i,pressure775,mul_sum]
      exact sum_congr rfl fun _ _ => mul_div_assoc ..
    simp [hp]
  · calc
      _ ≤ ∑ _i : D, 1 / δ :=
        sum_le_sum fun i _ => exponential776 hδ (hd i).1 (h i)
      _ = _ := by simp [div_eq_mul_inv]

theorem optimize776 {r Z : ℝ} (hr : 0 < r) (hz : 0 < Z) (h : ℝ) :
    let δ := r / Real.sqrt (2*Z^2 + h^2)
    0 < δ ∧ h*δ/2 + r/(2*Z^2) + h*(r+h*δ)^2/(4*δ*Z^2) =
      r/(2*Z^2)*(1+h*(Real.sqrt (2*Z^2 + h^2)+h)) := by
  let w := Real.sqrt (2*Z^2+h^2)
  have hw : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hsq : w^2 = 2*Z^2+h^2 := Real.sq_sqrt (by positivity)
  refine ⟨div_pos hr hw,?_⟩
  change h*(r/w)/2 + r/(2*Z^2) + h*(r+h*(r/w))^2/(4*(r/w)*Z^2) =
    r/(2*Z^2)*(1+h*(w+h))
  field_simp
  linarith only [congrArg (fun v => h*r*v) hsq,congrArg (fun v => h*v) hsq]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exponential776
#print axioms Erdos366.Skeleton.Neutral.totals776
#print axioms Erdos366.Skeleton.Neutral.optimize776
