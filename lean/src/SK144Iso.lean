import SK144Mixed
/-! Spectral 8735–8743 and 13283–13288. Evaluate the actual mixed
test on each assignment. No price or supply law is used. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Plan d G)

theorem iso_first (u : (first d p).Ω × (spare d p).Ω) :
    takeFirst d p (iso d p u) = u.1 :=
  congrArg Prod.fst ((iso d p).symm_apply_apply u)

theorem iso_spare (u : (first d p).Ω × (spare d p).Ω) :
    takeSpare d p (iso d p u) = u.2 :=
  rfl

/-- Subtraction recovers an exact spare row when that same exact
first row is available. No jet or quotient supply is asserted. -/
theorem recoverSpareRow (M : Matrix (TestIndex d) (Current d) (𝓞 E))
    (a : Fin p.A) (b : Fin (batch G)) (j : TestIndex d)
    (u : (first d p).Ω × (spare d p).Ω) :
    signal (XZ d p) a b (mixedRows d M j) (iso d p u) -
      signal (first d p) a b (M j) u.1 = signal (spare d p) a b (M j) u.2 := by
  rw [mixed_signal_add, iso_first, iso_spare, add_sub_cancel_left]

end
end Erdos366.Skeleton.Neutral
