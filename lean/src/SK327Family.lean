import SK319End
import SK169End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open Interlace Station LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {M j k b : ℕ}

theorem family327 (T : Slots E M) (hy : y ≠ 0) (hj : 0 < j) (hk : 0 < k) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, Even n → 0 < n →
      Sink.Exchange.Realizes T x y H 1 j k n := by
  refine ⟨factorHS k (5*Module.finrank ℚ E*j) (Masked.factor E j),factor_ge _ _ _,?_⟩
  intro n he hn
  let σ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨C⟩ := certify_mark T x y hy σ (canonical (Aut E)) he hn hj
  exact C.toCompact.realizes hn hj (cofinal C hk (grade T he hj k) (minor_of_shape (shape T n j k)))

def actual327 (x y : E) (T : Slots E M) (j k n : ℕ) : Prop :=
  ∃ X : ℝ, 192 ≤ X ∧
    ∃ p : Presentation x y (Incoming (Supply T n j) (Move E n j) k)
      (Remaining (Supply T n j) (Move E n j) k)
      (Leaves (dyad (2*n)) (tailDepth (dyad (2*n)))) n,
      p.Regular ∧ p.WithinBudget ∧ p.scalar = (fixedBatch T n j).scalar k X

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.family327
#print axioms Erdos366.Skeleton.Neutral.actual327
