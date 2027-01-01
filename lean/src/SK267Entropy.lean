import SK267Base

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


open WindowPrice
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
omit [IsGalois ℚ E]
set_option maxHeartbeats 9000000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

/-- Charging each leaf coordinate by its actual range requires no independence
between letters or between entries in the same batch. -/
theorem entropyCost267 {t : ℝ} (ht : 0 ≤ t) :
    (leaves267 d p a c Z t).UB ⊥ (Asymptotic.const Z.U (entropy267 d p a c * t)) := by
  simp only [leaves267,entropy267,Finset.sum_mul,map_sum]
  refine (Read.ub_finset_sup (S := fun _ => ⊥) ?_).mono le_rfl (Finset.sup_le fun _ _ => le_rfl)
  intro l _
  refine (Read.ub_finset_sup (S := fun _ => ⊥) ?_).mono le_rfl (Finset.sup_le fun _ _ => le_rfl)
  intro b _
  have hf : ∀ᶠ _ in (Z.U : Filter Z.ι), (p.pkt a c).env.Typed (p.tag l) ((p.pkt a c).leaf l b) :=
    .of_forall fun _ => (p.pkt a c).ht l b
  have h := Read.tap_ub (L := Z.series) (A := fun _ => (p.pkt a c).env)
    (f := fun _ => (p.pkt a c).leaf l b) (up t) 0 hf
  simp only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left ht,Sector.width_const,
    Asymptotic.mk_const] at h
  rw [mul_right_comm]
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.entropyCost267
