import IsolateShape

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open GainLink.Packet GainLink NumberField Finset Interlace Station Submodule Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {K I J : Type} [Field K] {k n v : ℕ}

variable [Fintype I] [Fintype J]
variable {q : J → ℕ} {o p : I → ℕ} {B : J → I → K} {A : I → I → K}

def Head (p : I → ℕ) (U : Submodule K (I → K)) (i : I) (w : I → K) : Prop :=
  ∃ a ∈ U, a ∈ before K p (p i + 1) ∧ piece K p (p i) a = w

theorem complete (hi : LinearIndependent K A)
    (hc : Fintype.card (Active q v) = Fintype.card (Active o v))
    (h : ∀ i, v ≤ o i → Head p (level K B q v) i (A i)) :
    LinearIndependent K (atLevel q B v) ∧
    ∀ t, Graded p (level K B q v) t =
      span K {w | ∃ i, v ≤ o i ∧ p i = t ∧ A i = w} := by
  choose F hf using fun i : Active o v => h i.val i.property
  have hh : Leads p (fun i : Active o v => p i.val) F (atLevel o A v) :=
    ⟨fun i => (hf i).2.1, fun i => (hf i).2.2⟩
  have hin : LinearIndependent K (atLevel o A v) := hi.comp _ Subtype.val_injective
  have hf' := independent hh hin
  have hr : span K (Set.range F) = level K B q v := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (hf i).1
    rw [finrank_span_eq_card hf',← hc]
    exact finrank_range_le_card _
  constructor
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    change _ = Module.finrank K (level K B q v)
    rw [← hr,finrank_span_eq_card hf']
    exact hc
  intro t
  let W := span K {w | ∃ i, v ≤ o i ∧ p i = t ∧ A i = w}
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := earlier_span hh hin (hr.symm ▸ hx.1) hx.2
    have hl : span K {w | ∃ i : Active o v, p i.val < t+1 ∧ F i = w} ≤
        W.comap (piece K p t) := by
      apply span_le.mpr
      rintro _ ⟨i,hj,rfl⟩
      change piece K p t (F i) ∈ W
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with h'|h'
      · have e : piece K p t (F i) = A i.val := by
          rw [← h']
          exact hh.head i
        rw [e]
        exact subset_span ⟨i.val,i.property,h',rfl⟩
      · have hz : piece K p t (F i) = 0 := piece_zero (hh.support i) h'
        rw [hz]
        exact W.zero_mem
    exact hl hx'
  · apply span_le.mpr
    rintro _ ⟨i,hio,rfl,rfl⟩
    obtain ⟨a,ha,hb,hd⟩ := h i hio
    exact ⟨a,⟨ha,hb⟩,hd⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.complete
