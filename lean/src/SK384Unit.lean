import SK381End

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


variable {A : Type} [CommRing A] (φ : A →+* ℂ)

theorem pos384 (r : Aˣ) : 0 < ‖φ r‖ :=
  norm_pos_iff.mpr (r.isUnit.map φ).ne_zero

theorem start384 (C : ℝ) (r : Aˣ) (a : A)
    (h : ‖φ a‖ = Real.exp (C - Real.log ‖φ r‖)) :
    ‖(Real.exp (-C):ℂ)*φ (a*(r:A))‖ = 1 := by
  rw [norm_mul,map_mul,norm_mul,h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    ← mul_assoc,← Real.exp_add,sub_eq_add_neg C,neg_add_cancel_left,Real.exp_neg,Real.exp_log (pos384 φ r)]
  exact inv_mul_cancel₀ (pos384 φ r).ne'

theorem inner384 (r t u : Aˣ) (a : A)
    (h : ‖φ a‖ = Real.exp (Real.log (‖φ r‖*‖φ t‖) - Real.log ‖φ u‖)) :
    ‖φ (normal381 r t (a*(u:A)))‖ = 1 := by
  have hr := pos384 φ r
  have ht := pos384 φ t
  have hu := pos384 φ u
  have he := congrArg (fun x => ‖φ x‖) (cancel381 r t (a*(u:A)))
  simp only [map_mul,norm_mul] at he
  rw [h,Real.exp_sub,Real.exp_log (mul_pos hr ht),Real.exp_log hu,
    div_mul_cancel₀ _ hu.ne'] at he
  exact mul_left_cancel₀ (mul_pos hr ht).ne' (he.trans (mul_one _).symm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pos384
#print axioms Erdos366.Skeleton.Neutral.start384
#print axioms Erdos366.Skeleton.Neutral.inner384
