import SK229Update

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
variable {C D : Type} [Fintype C] [Fintype D] (r : Readings E C G)
  (M : Matrix D C (𝓞 E)) (pr : Finset Nat.Primes) (l : ℕ)

abbrev cells229 (D : Type) := (Fin r.A × D) × Fin (batch G)

def row229 (i : cells229 r D) : Tap E r.env :=
  literal r i.1.1 i.2 (M i.1.2)

omit [IsGalois ℚ E] in
theorem same229 (u : Fin r.A × D → ℝ) :
    readings229 (prior228 r pr l) (row229 r M) (fun i => u i.1) =
      prior228 r pr l + tensor228 r M u := by
  unfold readings229 cells229 tensor228
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine congrArg (prior228 r pr l + ·) (Finset.sum_congr rfl fun a _ => ?_)
  exact Finset.sum_comm

omit [IsGalois ℚ E] in
omit [Fintype D] in
theorem rowRead229 (i : cells229 r D) (b : ℝ)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    (row229 r M i).read Z b = Read.tap (up b) (fun _ =>
      signal r i.1.1 i.2 (M i.1.2)) :=
  Read.tapMod_eq_tap (c := .full r.out) (literal r i.1.1 i.2 (M i.1.2)).typed


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cells229
#print axioms Erdos366.Skeleton.Neutral.row229
#print axioms Erdos366.Skeleton.Neutral.same229
#print axioms Erdos366.Skeleton.Neutral.rowRead229
