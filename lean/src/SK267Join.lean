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


theorem join267 {ι X : Type} {u : Ultrafilter ι} {L : Series u}
    [Finite X] [Nonempty X] {A : Env X}
    (B M P V F : Read L (fun _ => A)) {m p e : ℝ}
    (hM : M.UB F (Asymptotic.const u m))
    (hP : P.UB V (Asymptotic.const u p))
    (hV : V ≤ B ⊔ F)
    (hF : F.UB ⊥ (Asymptotic.const u e)) :
    (B ⊔ M ⊔ P ⊔ V).UB B (Asymptotic.const u (m+p+e)) := by
  have h := ((hM.sup hP).sup_left (B ⊔ F)).mono
    (show B ⊔ M ⊔ P ⊔ V ≤ B ⊔ F ⊔ (M ⊔ P) from
      sup_le (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right)) (le_sup_right.trans le_sup_right))
        (hV.trans le_sup_left))
    (show B ⊔ F ⊔ (F ⊔ V) ≤ B ⊔ F from sup_le le_rfl (sup_le le_sup_right hV))
  have hf := hF.sup_left B
  rw [sup_bot_eq] at hf
  rw [map_add,map_add]
  exact h.trans hf

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.join267
