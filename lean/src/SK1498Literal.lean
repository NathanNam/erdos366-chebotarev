import SK1495End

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


variable {C D Y : Type} [Fintype C] [Fintype Y]

omit [IsGalois ℚ E] in
theorem literalReindex1498 (r : Readings E C G) (M : Matrix D C (𝓞 E))
    (i : Fin r.A × D) (b : Fin (batch G)) (x : r.Ω) (e : Y ≃ Fin r.A × C) :
    (literal r i.1 b (M i.2)).x x =
      ∑ y : Y, (r.mix i.1 (e y).1 * M i.2 (e y).2) * r.value (e y).1 b (e y).2 x := by
  rw [e.sum_comp (fun z => (r.mix i.1 z.1 * M i.2 z.2) * r.value z.1 b z.2 x),
    Fintype.sum_prod_type]
  simp only [literal,signal,mul_assoc]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.literalReindex1498
