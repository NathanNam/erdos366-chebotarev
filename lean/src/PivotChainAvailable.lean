import PivotChainOrders
import PivotChainOutput

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

variable {r : ℕ} {T : Slots K M} (W : Batch T I J (copies r)) (hk : 0 < k)
  {X : ℝ} (hX : 192 ≤ X) (g : Aut K) (u : ℝ) (v : ℕ)

include hX in
theorem start (n : ℕ) (d : Lowering I J) :
    v ≤ (W.site d).state (W.job d) k 0 X g u ↔
      sent (rawOrder W hk X g u) (givenOrder W g u) (finalOrders W.displaced n g u) v d := by
  rcases d with ⟨i,c⟩|j
  · obtain ⟨hh,hu⟩ := (W.source i).begin_pair (W.ask i) hk hX g u
    obtain ⟨hl,hl'⟩ := (W.source i).end_pair (W.ask i) hk hX g u
    have h := two_steps v _ _ _ _ _ _ _ hh hu hl hl'
    cases c
    · simp only [sent,missing,lost,raw_seed,raw_upper]
      exact h.2.1
    · simp only [sent,missing,lost,raw_seed,raw_upper,raw_lower]
      exact h.2.2
  · change v ≤ (W.sink j).state (W.take j) k 0 X g u ↔ v ≤ W.displaced j g u
    rw [W.initial_displaced hk]

include hX in
theorem sink_rule (n : ℕ) (d : Lowering I J) :
    let q := rawOrder W hk X g u
    let b := givenOrder W g u
    let a := finalOrders W.displaced n g u
    ∃ p : Line k, (∀ t, live q v d t → p ≠ some t) ∧
      (∀ t, (∀ s, p = some s → t < s) → live q v d t) ∧
      ∀ l, v ≤ W.scalar k X (d,l) g u ↔
        (∃ t, live q v d t ∧ l = some t) ∨ (sent q b a v d ∧ l = p) := by
  let A := W.site d
  let R := W.job d
  have h := chain_rule (k:=k) (fun m => A.state R k m X g u)
    (fun m => A.fresh R k m X g u) (fun l => W.scalar k X (d,l) g u) v
    (fun _ ht => (A.compare_one R hk hX ht g u).1)
    (fun t => (A.compare_one R hk hX t.isLt g u).2)
    (by rw [A.ends]; rfl)
  dsimp only [A,R] at h
  rw [start W hk hX g u v n d] at h
  dsimp only
  simp only [live,raw_fresh]
  exact h

include hX in
theorem available (n : ℕ) :
    Nonempty (Cut (rawOrder W hk X g u) (givenOrder W g u) (finalOrders W.displaced n g u)
      (finalOrders (W.scalar k X) n g u) v) := by
  choose p hi he ho using sink_rule W hk hX g u v n
  exact ⟨⟨p,all_three W hk hX g u v,hi,he,fun _ => Iff.rfl,ho⟩⟩

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.start
#print axioms Census.Pivot.sink_rule
#print axioms Census.Pivot.available
