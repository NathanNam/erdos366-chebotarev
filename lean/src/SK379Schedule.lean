import SK379Raw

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
variable (T : Slots K M)

theorem schedule379 (d₀ : Listing (Aut K))
    (hs : ∀ t b, (d₀.seq t b).Pairwise (fun i l => T.label i ≤ T.label l))
    (hm : StrictMono (mesh n j)) (m : ℕ) :
    (∀ e ∈ schedule d₀ n j m, e.l < mesh n j m) ∧
    (schedule d₀ n j m).Pairwise (fun e f => e.up = f.up → raw379 T e ≤ raw379 T f) := by
  induction m with
  | zero => simp [schedule]
  | succ m ih =>
    rw [schedule]
    let W := fun b => phase (d₀.seq m b) b (mesh n j m) (mesh n j (m+1))
    have he (b : Bool) (e : Event (Aut K)) (h : e ∈ W b) :
        e.l = mesh n j m ∧ e.up = b := by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,rfl⟩
    have hi (e : Event (Aut K)) (h : e ∈ W true ++ W false) : e.l = mesh n j m := by
      rcases List.mem_append.mp h with h|h
      · exact (he _ e h).1
      · exact (he _ e h).1
    have hp (b : Bool) : (W b).Pairwise (fun e f => e.up = f.up → raw379 T e ≤ raw379 T f) := by
      unfold W phase
      apply List.pairwise_map.mpr
      exact (hs m b).imp fun h _ => Nat.add_le_add_left h _
    constructor
    · intro e h
      rcases List.mem_append.mp h with h|h
      · exact (ih.1 e h).trans (hm (Nat.lt_succ_self m))
      · exact (hi e h).trans_lt (hm (Nat.lt_succ_self m))
    · refine List.pairwise_append.mpr ⟨ih.2, List.pairwise_append.mpr ⟨hp true,hp false,?_⟩,?_⟩
      · intro e he₁ f hf₁ h
        rw [(he true e he₁).2, (he false f hf₁).2] at h
        contradiction
      · intro e he₁ f hf₁ _
        exact (below379 T ((ih.1 e he₁).trans_eq (hi f hf₁).symm)).le

theorem ordered379 (hj : 0 < j) (hm : StrictMono (mesh n j)) :
    ∃ d₀ : Listing (Aut K),
      (∀ a ∈ schedule d₀ n j j, if a.up then tag379 T n a ≤ 2*mid379 M n
                                else 2*mid379 M n ≤ tag379 T n a) ∧
      (schedule d₀ n j j).Pairwise
        (fun a b => if a.up then tag379 T n a ≤ tag379 T n b else tag379 T n b ≤ tag379 T n a) := by
  obtain ⟨d₀,hd⟩ := listing379 T
  obtain ⟨ha,hp⟩ := schedule379 T d₀ hd hm j
  have h (e) (he : e ∈ schedule d₀ n j j) : raw379 T e < mid379 M n :=
    bound379 T (((ha e he).trans_eq (mesh_end n j hj)).le.trans (Nat.div_le_self _ _))
  refine ⟨d₀,?_,?_⟩
  · intro a ha₀
    have hi := h a ha₀
    cases hu : a.up <;> simp [tag379,level379,hu] <;> omega
  · refine hp.imp_of_mem ?_
    intro e f he hf ht
    have he' := h e he
    have hf' := h f hf
    cases hu : e.up <;> cases hv : f.up <;> simp [tag379,level379,hu,hv] at ht ⊢ <;> omega

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.schedule379
#print axioms Erdos366.Skeleton.Neutral.ordered379
