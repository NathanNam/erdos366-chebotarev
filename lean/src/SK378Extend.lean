import SK378Step
import SK378Tag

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

variable {p : Samples K → Spec} {v w : State (Samples K) n} (x y c d : K)
    (g : Event (Aut K) → ℕ) (k : ℕ)

theorem extend378 (A : Net.System K n) (L : List (Event (Aut K))) (hr : Runs p label v L w)
    (hs : ∀ a ∈ L, if a.up then g a ≤ k else k ≤ g a)
    (hp : L.Pairwise (fun a b => if a.up then g a ≤ g b else g b ≤ g a))
    (f : A.S → ℕ) (h₀ : good378 A.r f k)
    (hl : ∀ a ∈ L, good378 A.r f (g a)) :
    let B := Net.extend p label x y c d A v L
    ∃ b : B.S → ℕ, good378 B.r b k ∧ ∀ F : Census.Pair K × ℕ → ℕ,
      (∑ s, F (rows B s,b s)) =
        (∑ s, F (rows A s,f s)) + (L.map (tagged378 n p g F)).sum := by
  induction L generalizing A v with
  | nil =>
    refine ⟨f,h₀,fun F => ?_⟩
    rw [List.map_nil,List.sum_nil,add_zero]
    rfl
  | cons e tail ih =>
    rw [Runs] at hr
    rw [List.pairwise_cons] at hp
    let D := A.add p label x y c d v e
    let b : D.S → ℕ := Sum.elim f (fun _ => g e)
    have ha := hl e (by simp)
    have hb : good378 D.r b k :=
      next378 (J:=e.Aux p label n) A.r e.up f (g e) k (hs e (by simp)) ha h₀
    have hc : ∀ a ∈ tail, good378 D.r b (g a) := fun a h =>
      next378 (J:=e.Aux p label n) A.r e.up f (g e) (g a) (hp.1 a h) ha
        (hl a (List.mem_cons_of_mem _ h))
    obtain ⟨u,hu,ht⟩ := ih D hr.2 (fun a h => hs a (List.mem_cons_of_mem _ h)) hp.2 b hb hc
    refine ⟨u,hu,fun F => ?_⟩
    exact (ht F).trans (by
      rw [List.map_cons,List.sum_cons,← add_assoc]
      exact congrArg (· + _) (sum378 x y c d A hr.1 f g F))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extend378
