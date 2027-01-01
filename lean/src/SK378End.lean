import SK378Extend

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

theorem matrix378 (x y c d : K) (p : Samples K → Spec) (d₀ : Listing (Aut K))
    (hj : 0 < j) (he : Even n) (g : Event (Aut K) → ℕ) (k : ℕ)
    (hs : ∀ a ∈ schedule d₀ n j j, if a.up then g a ≤ k else k ≤ g a)
    (hp : (schedule d₀ n j j).Pairwise (fun a b => if a.up then g a ≤ g b else g b ≤ g a)) :
    let B := Net.matrix n p label x y c d (schedule d₀ n j j)
    ∃ b : B.S → ℕ, good378 B.r b k ∧ ∀ F : Census.Pair K × ℕ → ℕ,
      (∑ s, F (rows B s,b s)) = ((schedule d₀ n j j).map (tagged378 n p g F)).sum := by
  let A := Net.beginNet K (Samples K) n
  let f : A.S → ℕ := fun _ => 0
  have ha (t : ℕ) : good378 A.r f t := by
    intro i l _
    change Option Empty at i l
    cases i with
    | some a => exact Empty.elim a
    | none =>
      cases l with
      | some a => exact Empty.elim a
      | none => exact le_rfl
  obtain ⟨b,hb,h⟩ := extend378 x y c d g k A _ (complete p label d₀ hj he)
    hs hp f (ha _) (fun _ _ => ha _)
  refine ⟨b,hb,fun F => ?_⟩
  have hz : (∑ s, F (rows A s,f s)) = 0 :=
    show (∑ s : Empty, F (rows A s,f s)) = 0 by simp
  exact (h F).trans (by rw [hz,zero_add])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.matrix378
