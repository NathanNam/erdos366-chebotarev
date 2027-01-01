import SK1502Data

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


open Erdos366.BillIdentity Erdos366.RegisterGate Erdos366.ShadowGate
open Erdos366.UniformStep Erdos366.MarkerFee WindowPrice
open scoped BigOperators NumberField
set_option maxHeartbeats 4400000
set_option maxRecDepth 19000

variable (p : Plan d G) {J : Type}
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (i : Alphabet d)

omit [IsGalois ℚ E] in
theorem posShare1502 : ∀ l, 0 < share d l := by
  intro l
  unfold share
  positivity

omit [IsGalois ℚ E] in
theorem tall1502 :
    ∀ j, ∀ a ∈ entries1502 d p e i j, a.height = marker G := by
  intro j a ha
  unfold entries1502 list1502 at ha
  rcases List.mem_append.mp ha with h|h <;>
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h <;> rfl

omit [IsGalois ℚ E] in
theorem width1502 :
    Widths G (entries1502 d p e i) [] (share d) (pad G) := by
  refine Erdos366.MarkerFee.widths (posShare1502 d) (pad_pos G).le ?_ ?_
  · intro j a ha
    have h₀ := a.pos
    apply Real.log_pos
    apply (one_lt_div h₀).mpr
    unfold entries1502 list1502 at ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
      exact mul_lt_mul_of_pos_left r.2.2.lt p.pos
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
      exact mul_lt_mul_of_pos_left r.2.2.lt one_pos
  · intro r hr
    cases hr

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.posShare1502
#print axioms Erdos366.Skeleton.Neutral.tall1502
#print axioms Erdos366.Skeleton.Neutral.width1502
