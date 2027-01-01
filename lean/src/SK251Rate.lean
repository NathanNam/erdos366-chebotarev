import SK250End
import H57Estimate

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


variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Finite J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)

/-- The actual assignment set varies with the seed scale. Its logarithmic
cost, including the extra unit per sensor, is sublinear. -/
theorem rate251 :
    Tendsto (fun r : ℝ => (Fintype.card D : ℝ) *
      (1 + Real.log (Nat.card (P.Assign r))) / r) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
  simpa only [mul_div_assoc,add_div,add_zero,mul_zero] using
    (h.add P.tends_log_card).const_mul (Fintype.card D : ℝ)

/-- The coefficient multiplying the normalized loss is fixed before
the scale tends to infinity. Its sign is unrestricted. -/
theorem small251 (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, (κ/r) * ((Fintype.card D : ℝ) *
      (1 + Real.log (Nat.card (P.Assign r)))) ≤ ε := by
  have h := (rate251 P).const_mul κ
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with r hr
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact le_of_lt hr

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rate251
#print axioms Erdos366.Skeleton.Neutral.small251
