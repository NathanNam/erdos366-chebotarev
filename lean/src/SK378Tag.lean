import SK375Layout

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


open Global366.SlotEnergy.Component
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

open Global366.SlotEnergy.Component.Splice Global366.SlotEnergy.Component.Splice.Cross
open Census Masked LiftChain NumberField Finset Interlace
variable {K : Type} [Field K] [NumberField K] {M j : ℕ}
open Net
set_option maxHeartbeats 5800000

def tagged378 (n : ℕ) (p : Samples K → Spec)
    (g : Event (Aut K) → ℕ) (F : Census.Pair K × ℕ → ℕ) (e : Event (Aut K)) :=
  Census.score n p (fun a => F (a,g e)) e

variable {p : Samples K → Spec} {v w : State (Samples K) n} {e : Event (Aut K)}
  (x y c d : K)

theorem sum378 (A : Net.System K n) (hr : e.Ready p label v)
    (f : A.S → ℕ) (g : Event (Aut K) → ℕ) (F : Census.Pair K × ℕ → ℕ) :
    (∑ s, F (rows (A.add p label x y c d v e) s, Sum.elim f (fun _ => g e) s)) =
      (∑ s, F (rows A s, f s)) + tagged378 n p g F e := by
  change (∑ s : A.S ⊕ e.Aux p label n, F (rows (A.add p label x y c d v e) s,
    Sum.elim f (fun _ => g e) s)) = _
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (·+·) rfl ?_
  simp_rw [supplied x y c d A hr]
  unfold tagged378 Census.score
  rw [← sum_filter]
  exact (Finset.sum_subtype _ (by simp) (fun i => F (item n p e i,g e))).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tagged378
#print axioms Erdos366.Skeleton.Neutral.sum378
