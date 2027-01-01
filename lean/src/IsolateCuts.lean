import IsolateObserve

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open Chain Volume Join Masked
variable {x y c d : K} {T : Slots K M} {B : Axis T → Net.System K n}

theorem assembled_cuts (D : Fit T B j)
    {Y : ∀ q, (K →ₐ[ℚ] ℂ) → Matrix (Coord n (B q).S) (Coord n (B q).S) ℂ}
    (h : ∀ q, (B q).UnitCuts x y c d (spec T (rep q)) label (goal (spec T (rep q)) n) (Y q)) :
    Cuts x y c d T n j
      (fun ρ => Masked.assemble (S:=fun q => (B q).S) (fun q => columns (D.e q) n) D.a
        (fun q i a => Y q ρ i a)) := by
  intro g u k hk τ
  let q := axis T g
  have hq : mask T (rep q) g := (axis_rep q).symm
  obtain ⟨⟨l⟩,hb⟩ := h q τ (g,u) k
  obtain ⟨w,hw⟩ := (D.input g u).equiv_active hk
  obtain ⟨v,hv⟩ := (output_support (A:=B q) (f:=(fixedBatch T n j).displaced) hq
    (D.target g u)).equiv_active hk
  refine ⟨⟨v.symm.trans (l.trans w)⟩,fun e => ?_⟩
  let m := v.trans (e.trans w.symm)
  have hh := (hb m).reorder v v
  convert hh using 1
  ext i a
  obtain ⟨s,rfl⟩ := v.surjective i
  obtain ⟨t,rfl⟩ := v.surjective a
  have hs : e (v s) = w (m s) := (w.apply_symm_apply _).symm
  have hor := assemble_in (S:=fun q => (B q).S) (fun q => columns (D.e q) n) D.a
    (fun q i b => Y q τ i b) ⟨q,(m s).val⟩
  simp only [Matrix.of_apply,hs,hw,hv]
  rw [show ((indexAt T B (axis T g)).trans D.a) (m s).val = D.a ⟨q,(m s).val⟩ from rfl,hor]
  refine (observe_pad x y c d (D.e q) g τ (fun r => Y q τ (m s).val r) t.val).trans ?_
  change _ = observe x y c d g τ (fun r => Y q τ (m (v.symm (v s))).val r) (v.symm (v t)).val
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.assembled_cuts
