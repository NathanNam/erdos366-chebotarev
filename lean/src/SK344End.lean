import SK344Pair
import SK343End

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Station
variable {M j k Z : ℕ} (T : Slots E M)

open Finset
local notation "R[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k

theorem pair344 (n j k : ℕ) (φ : E →+* ℂ) (g : Aut E) :
    ∃ e : Equiv.Perm R[n,j,k], ∀ l X u,
      sorted343 T (fixedBatch T n j) l X g u =
        (fixedBatch T n j).scalar k X (e l) g u ∧
      sorted343 T (fixedBatch T n j) l X (partner φ g) u =
        (fixedBatch T n j).scalar k X (e l) (partner φ g) u := by
  obtain ⟨e,he,hg,hp⟩ := double344 T g _ (T.distinct φ g)
  exact ⟨perm343 T e n j k,fun l X u => ⟨recover343 T e he l X _ hg u,
    recover343 T e he l X _ hp u⟩⟩

theorem atLabel344 (n j k N : ℕ) (X : ℝ) (z : ℕ → ℝ) (φ : E →+* ℂ) (g : Aut E) :
    let W := fixedBatch T n j
    let f := fun q : Prof E => labelGrid N z (gridValues z q g)
      (if partner φ g = g then (fun _ => 0) else gridValues z q (partner φ g))
    (∑ l : R[n,j,k], f (sorted343 T W l X)) =
      ∑ l : R[n,j,k], f (W.scalar k X l) := by
  intro W f
  obtain ⟨e,he⟩ := pair344 T n j k φ g
  refine Eq.trans ?_ (Equiv.sum_comp e (fun l => f (W.scalar k X l)))
  refine sum_congr rfl fun l _ => ?_
  have hg : gridValues z (sorted343 T W l X) g = gridValues z (W.scalar k X (e l)) g :=
    funext fun m => congrArg (Nat.cast : ℕ → ℝ) (he l X (z m)).1
  have hp : gridValues z (sorted343 T W l X) (partner φ g) =
      gridValues z (W.scalar k X (e l)) (partner φ g) :=
    funext fun m => congrArg (Nat.cast : ℕ → ℝ) (he l X (z m)).2
  dsimp only [f]
  rw [hg,hp]

theorem arch344 (n j k N : ℕ) (X : ℝ) (z : ℕ → ℝ) :
    let W := fixedBatch T n j
    (∑ l : R[n,j,k], archGrid N z (sorted343 T W l X)) =
      ∑ l : R[n,j,k], archGrid N z (W.scalar k X l) := by
  intro W
  simp only [archGrid,← Finset.sum_div]
  refine congrArg (· / (Module.finrank ℚ E : ℝ)) ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun φ _ => ?_
  unfold archEmbedding
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun g _ => atLabel344 T n j k N X z φ g

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pair344
#print axioms Erdos366.Skeleton.Neutral.atLabel344
#print axioms Erdos366.Skeleton.Neutral.arch344
