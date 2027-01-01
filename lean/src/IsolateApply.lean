import IsolatePacket

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open Chain Volume LiftChain
set_option maxRecDepth 2600
set_option maxHeartbeats 6000000
variable {k : ℕ} {x y : K} {T : Slots K M}

theorem expanded (C : Certified T x y n j) (hk : 0 < k)
    (hg : GradeLift T n j k) (hm : MinorLift T n j k) (X : ℝ) (hX : 192 ≤ X) :
    ∃ F : (fixedBatch T n j).Layout hk X x y n,
      C.toCompact.Extended ((fixedBatch T n j).made hk (dyad_bounds (2*n)).1 (enough T n j k) hX F) := by
  let W := fixedBatch T n j
  choose G hG using fun l => hg hk X hX x y (C.F l)
  refine ⟨G 0,?_⟩
  let D := W.made hk (dyad_bounds (2*n)).1 (enough T n j k) hX (G 0)
  have hp : D.flag.c = (G 0).c ∧ D.flag.d = (G 0).d ∧ D.flag.old = (G 0).old :=
    cast_plan n ((W.sheet hk).count X) (G 0)
  have hc : D.flag.c = (C.F 0).c := hp.1.trans (hG 0).1
  have hd : D.flag.d = (C.F 0).d := hp.2.1.trans (hG 0).2.1
  have hq : counts D.marked = (W.sheet hk).sourceOrders X := (W.sheet hk).count X
  constructor
  · intro l
    let P : Plan x y n (counts D.marked) (W.scalar k X) := by rw [hq]; exact G l
    have ht : P.c = (G l).c ∧ P.d = (G l).d ∧ P.old = (G l).old :=
      cast_plan n hq (G l)
    exact ⟨P,ht.1.trans ((hG l).1.trans ((C.same_c l).trans hc.symm)),
      ht.2.1.trans ((hG l).2.1.trans ((C.same_d l).trans hd.symm)),ht.2.2.trans (hG l).2.2⟩
  · intro g m hl a _ τ
    let u : Freq := ⟨D.mesh.z m,D.left_pos m hl⟩
    obtain ⟨he,ht⟩ := C.units g u (a+1) (Nat.succ_pos a) τ
    have h : Test x y D.flag.c D.flag.d g τ (expand k (C.X τ))
        (fun i => counts D.marked i g u.val) (finalOrders D.scalar n g u.val) (a+1) := by
      rw [hc,hd,hq]
      exact hm hk X hX x y (C.F 0).c (C.F 0).d (C.F 0).det g u _ (Nat.succ_pos a) τ (C.X τ) he ht
    exact h (D.pair g u.val u.property (a+1) (Nat.succ_pos a))

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.expanded
