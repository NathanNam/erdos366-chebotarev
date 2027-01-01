import SK254End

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


open PowerPrice
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω

/-- Recover the common height by transporting the all-sites property,
without identifying individual site indices across a dependent equality. -/
theorem height280 {r T : ℝ} (F : IntermediateField K Ω)
    (R : Rig F (P.Assign r) P.Term)
    (he : extend197 F.val.toRingHom R.trial = (P.rig ι₀ 1 T true r).trial) :
    ∀ j, R.top j = WindowPrice.Mux.height 1 T := by
  have h : ∀ j : (extend197 F.val.toRingHom R.trial).S,
      (extend197 F.val.toRingHom R.trial).site j = up (WindowPrice.Mux.height 1 T) := by
    rw [he]
    exact fun _ => rfl
  intro j
  have hs : up (R.top j) = up (WindowPrice.Mux.height 1 T) := h j
  simpa only [temp_up] using congrArg (temp 0) hs

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.height280
