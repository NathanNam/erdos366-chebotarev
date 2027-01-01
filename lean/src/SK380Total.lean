import SK378End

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

variable (T : Slots K M) (C : Axis T) (n j : ℕ) (d₀ : Listing (Aut K))

theorem total380 (hj : 0 < j) (g : Event (Aut K) → ℕ) (s : Option (Move K n j) → ℕ)
    (hs : ∀ v : Move K n j, used T C v → s (some v) = g (action n v.2.2.1 v.1 v.2.2.2))
    (F : Census.Pair K × ℕ → ℕ) :
    ((schedule d₀ n j j).map (tagged378 n (ownerProfile T C) g F)).sum =
    ∑ v : Chosen T C n j, F (Census.pair T v.val, s (some v.val)) := by
  rw [by_actor]
  rw [← Finset.sum_subtype (univ.filter (fun v : Move K n j => used T C v))
    (by simp) (fun v => F (Census.pair T v, s (some v))),sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  simp only [tagged378,Census.score]
  rw [by_indices j n,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun b _ => ?_
  let v : Move K n j := (h,i,t,b)
  change (if used T C v then F (item n (ownerProfile T C) (action n t h b) i, g (action n t h b)) else 0) =
    (if used T C v then F (Census.pair T v,s (some v)) else 0)
  by_cases hv : used T C v
  · rw [ite_eq_left hv,ite_eq_left hv,hs v hv]
    exact congrArg (fun a => F (a,g (action n t h b))) (item_eq T C n j hj v hv)
  · rw [ite_eq_right hv,ite_eq_right hv]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total380
