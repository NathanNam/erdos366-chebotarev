import PivotActualLines

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 2700
variable {K : Type} [Field K] [NumberField K] {M Z : ℕ} {X : ℝ}

open Census.Pivot
variable (T : Slots K M) (g : Aut K)

structure Values (X : ℝ) (i : Supply T 2 1) (hi lo : ℕ) : Prop where
  seed : inputs T g X (seedIx i) = 7
  upper : inputs T g X (feedIx i false) = hi
  lower : inputs T g X (feedIx i true) = lo
  first : inputs T g X (freshIx (.inl (i,false)) 0) = 7
  last : inputs T g X (freshIx (.inl (i,false)) 1) = hi
  delivery : given T g i = lo

theorem read_values (hX : 192 ≤ X) (i : Supply T 2 1) (hi lo : ℕ)
    (ha : let W := fixedBatch T 2 1
          ∃ a, (W.source i).hit a g 2 ∧ (W.ask i).H a = hi ∧
            (W.ask i).L a = lo ∧ (W.ask i).high g = false) :
    Values T g X i hi lo := by
  let W := fixedBatch T 2 1
  let A := W.source i
  let R := W.ask i
  let z := copies (dyad (2*2))
  obtain ⟨a,h,hH,hL,hg⟩ := ha
  change A.hit a g 2 at h
  change R.H a = hi at hH
  change R.L a = lo at hL
  change R.high g = false at hg
  constructor
  · change A.readPacket (seedPattern K z) X g 2 = 7
    rw [packet_seed,Station.seed,core_on h]
    exact cap_eq
  · change A.readPacket (upperPattern R) X g 2 = hi
    rw [Station.packet_upper,extn_on hX h,hH]
  · change A.readPacket (lowerPattern R) X g 2 = lo
    rw [packet_lower,Station.feed,Pi.add_apply,Pi.add_apply,extn_on hX h,core_on h,hL]
    simp [Ask.bump,Ask.select,hg]
  · change A.readPacket (freshPattern (Z:=z) R.first 1 Nat.zero_lt_one 0) X g 2 = 7
    rw [packet_fresh,Station.fresh,extn_on hX h]
    change path 1 1 z z (R.H a) = 7
    rw [path,ite_eq_right (by decide),Nat.sub_self,ramp_start Nat.zero_lt_one (R.cap a)]
    exact cap_eq
  · change A.readPacket (freshPattern (Z:=z) R.first 1 Nat.zero_lt_one 1) X g 2 = hi
    rw [packet_fresh,Station.fresh,extn_on hX h]
    change path 1 (2*1) z z (R.H a) = hi
    rw [path_end,hH]
  · change A.requested R g 2 = lo
    rw [requested_on A R h,hg]
    exact hL

theorem main_values (hX : 192 ≤ X) : Values T g X (mainIx T g) 2 2 :=
  read_values T g hX _ _ _ (main_ask T g)

theorem side_values (hX : 192 ≤ X) : Values T g X (sideIx T g) 4 0 :=
  read_values T g hX _ _ _ (side_ask T g)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
#print axioms read_values
#print axioms main_values
#print axioms side_values
