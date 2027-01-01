import PivotChainBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

variable {r : ℕ} {T : Slots K M} (W : Batch T I J (copies r)) (hk : 0 < k)
  {X : ℝ} (hX : 192 ≤ X) (g : Aut K) (u : ℝ) (v : ℕ)

def rawOrder (W : Batch T I J (copies r)) (hk : 0 < k) (X : ℝ) (g : Aut K) (u : ℝ)
    (i : Incoming I J k) := (W.sheet hk).sourceOrders X i g u

def givenOrder (W : Batch T I J (copies r)) (g : Aut K) (u : ℝ)
    (i : I) := W.delivered i g u

theorem raw_seed (i : I) :
    rawOrder W hk X g u (seedIx i) = (W.source i).seed (copies r) g u := by
  change (W.source i).readPacket (seedPattern K (copies r)) X g u = _
  rw [packet_seed]

theorem raw_upper (i : I) :
    rawOrder W hk X g u (feedIx i false) = (W.source i).extn (W.ask i).H X g u := by
  change (W.source i).readPacket (upperPattern (W.ask i)) X g u = _
  rw [Station.packet_upper]

theorem raw_lower (i : I) :
    rawOrder W hk X g u (feedIx i true) = (W.source i).feed (W.ask i) X g u := rfl

theorem raw_fresh (d : Lowering I J) (t : Fin (2*k)) :
    rawOrder W hk X g u (freshIx d t) = (W.site d).fresh (W.job d) k t.val X g u := by
  have eq : rawOrder W hk X g u (freshIx d t) =
      (W.site d).readPacket (freshPattern (Z:=copies r) (W.job d) k hk t.val) X g u := by
    rcases d with ⟨i,(_|_)⟩|j <;> rfl
  rw [eq,packet_fresh]

include hX in
theorem all_three (i : I) :
    v ≤ givenOrder W g u i ↔ v ≤ rawOrder W hk X g u (seedIx i) ∧
      ∀ t, v ≤ rawOrder W hk X g u (feedIx i t) := by
  rw [Bool.forall_bool,raw_upper,raw_lower,raw_seed,givenOrder,Batch.delivered,
    ← ((W.source i).end_pair (W.ask i) hk hX g u).1,
    ← ((W.source i).begin_pair (W.ask i) hk hX g u).1]
  omega

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.raw_seed
#print axioms Census.Pivot.raw_upper
#print axioms Census.Pivot.raw_lower
#print axioms Census.Pivot.raw_fresh
#print axioms Census.Pivot.all_three
