import PivotActualMatch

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

theorem lower_fresh (hX : 192 ≤ X) :
    inputs T g X (freshIx (.inl (sideIx T g,true)) 0) = 4 ∧
    inputs T g X (freshIx (.inl (sideIx T g,true)) 1) = 0 := by
  let W := fixedBatch T 2 1
  let A := W.source (sideIx T g)
  let R := W.ask (sideIx T g)
  let z := copies (dyad (2*2))
  obtain ⟨a,h,hH,hL,_⟩ := side_ask T g
  change A.hit a g 2 at h
  change R.H a = 4 at hH
  change R.L a = 0 at hL
  constructor
  · change A.readPacket (freshPattern (Z:=z) R.second 1 Nat.zero_lt_one 0) X g 2 = 4
    rw [packet_fresh,Station.fresh,extn_on hX h]
    change path 1 1 (R.top a) (R.H a) (R.L a) = 4
    rw [path,ite_eq_right (by decide),Nat.sub_self,ramp_start Nat.zero_lt_one (R.ordered a),hH]
  · change A.readPacket (freshPattern (Z:=z) R.second 1 Nat.zero_lt_one 1) X g 2 = 0
    rw [packet_fresh,Station.fresh,extn_on hX h]
    change path 1 (2*1) (R.top a) (R.H a) (R.L a) = 0
    rw [path_end,hL]

/-- Both possible kinds of extra output occur in one and the same
positive cut on the actual compact and packet orders. -/
theorem picks (hX : 192 ≤ X)
    (C : Cut (inputs T g X) (given T g) (target T g) (outputs T g X) 1) :
    C.p (.inl (mainIx T g,false)) = none ∧ C.p (.inl (sideIx T g,true)) = some 1 := by
  have p := main_values T g hX
  have m := lower_fresh T g hX
  constructor
  · cases h : C.p (.inl (mainIx T g,false)) with
    | none => rfl
    | some t =>
      exfalso
      apply C.inactive _ _ _ h
      unfold live
      fin_cases t
      · exact p.first.symm ▸ (show 1 ≤ 7 by decide)
      · exact p.last.symm ▸ (show 1 ≤ 2 by decide)
  · cases h : C.p (.inl (sideIx T g,true)) with
    | none =>
      have hv := C.earlier (.inl (sideIx T g,true)) 1 (by simp [h])
      unfold live at hv
      rw [m.2] at hv
      exact False.elim ((by decide : ¬ 1 ≤ (0:ℕ)) hv)
    | some t =>
      fin_cases t
      · exfalso
        apply C.inactive _ _ _ h
        unfold live
        exact m.1.symm ▸ (show 1 ≤ 4 by decide)
      · rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
#print axioms lower_fresh
#print axioms picks
