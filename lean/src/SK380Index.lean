import SK380Total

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

theorem index380 (T : Slots K M) (C : Axis T) (x y c d : K) (d₀ : Listing (Aut K))
    (hj : 0 < j) (he : Even n) (g : Event (Aut K) → ℕ) (s : Option (Move K n j) → ℕ)
    (hs : ∀ v : Move K n j, used T C v → s (some v) = g (action n v.2.2.1 v.1 v.2.2.2))
    (ha : ∀ a ∈ schedule d₀ n j j, if a.up then g a ≤ s none else s none ≤ g a)
    (hp : (schedule d₀ n j j).Pairwise (fun a b => if a.up then g a ≤ g b else g b ≤ g a)) :
    let A := Net.component x y c d n j d₀ (mask T (rep C))
    ∃ I : Index T C A j, ∀ i l, A.r i ≤ A.r l → s (i.map I.col) ≤ s (l.map I.col) := by
  let A := network T C n j x y c d d₀
  obtain ⟨b,hb,ht⟩ := matrix378 x y c d (ownerProfile T C) d₀ hj he g (s none) ha hp
  obtain ⟨f,hf⟩ := match_fibers (fun a : A.S => (rows A a,b a))
    (fun v : Chosen T C n j => (Census.pair T v.val,s (some v.val)))
    (fun F => (ht F).trans (total380 T C n j d₀ hj g s hs F))
  let I : Index T C A j := ⟨f,fun a => (Prod.mk.inj (hf a)).1⟩
  have h (a : Option A.S) : s (a.map I.col) = a.elim (s none) b := by
    cases a with
    | none => rfl
    | some a => exact (Prod.mk.inj (hf a)).2
  refine ⟨I,fun i l hil => ?_⟩
  exact (h i).le.trans ((hb i l hil).trans (h l).ge)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.index380
