import SK282Actual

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


open Finset PowerPrice
open scoped BigOperators
attribute [local instance] Cone.costs
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
local notation "ι₀" => algebraMap E (AlgebraicClosure E)
variable (D : PairData181)
local notation "U₀" => system196 D ι₀ (embedding196 E)
set_option maxHeartbeats 9000000


omit [IsGalois ℚ E] in
/-- Only the pooled second moment is used. The sample space includes
all embeddings, all packet assignments and the actual batch index. -/
theorem mean282 (z w : L × Gal(E/ℚ) × Band)
    (tap : WindowPrice.TapList (p.pkt a (.inl (.inl i))).Ω)
    (top : Fin 2 × Fin (batch G) → ℝ) :
    let R := solo282 d p a i l z w tap top
    (𝔼 k : Fin (batch G), 𝔼 φ : E →+* ℂ, 𝔼 r, ‖φ ((R.win (0,k)).x r : E)‖^2) + 1 ≤
      Real.sqrt (1+(rmsCap d p a i l)^2)^2 := by
  have : Nonempty (Fin (batch G)) := Fin.pos_iff_nonempty.mp (Nat.cast_pos.mp (batch_pos G))
  have h := batch261 d p a i l z.2.1
  simp_rw [exact261] at h
  rw [expect_add_distrib,Fintype.expect_const] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mean282
