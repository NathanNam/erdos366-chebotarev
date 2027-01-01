import CorrLinearity
import CorrDirect
import CorrFar

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

variable {T : Operator} {K : ℝ → ℝ → ℝ}

theorem eval_grid (hl : LinearTest T)
    (he : ∀ a b : ℝ, 0 < a → 0 < b → Eval T (ramp a b) (K a b))
    (D : Mesh) (x y : ℕ → ℝ) : Eval T (corr D x y) (gridSum (fun a b => -(K a b)) D x y) := by
  have hn (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      Eval T (fun u => -(ramp a b u)) (-(K a b)) := by
    simpa only [neg_one_mul] using (he a b ha hb).scale hl (-1)
  unfold corr gridSum
  apply eval_sum hl (N := D.N) (fun i u =>
    ∑ j ∈ range D.N, x i*y j*row (fun a b => -(ramp a b u)) D i j)
  intro i hi
  apply eval_sum hl (N := D.N) (fun j u =>
    x i*y j*row (fun a b => -(ramp a b u)) D i j)
  intro j hj
  obtain ⟨ha,hb⟩ := BandArch.cell D hi
  obtain ⟨hc,hd⟩ := BandArch.cell D hj
  exact (((hn _ _ (ha.trans hb) (hc.trans hd)).minus hl (hn _ _ (ha.trans hb) hc)).minus hl
    ((hn _ _ ha (hc.trans hd)).minus hl (hn _ _ ha hc))).scale hl (x i*y j)

theorem eval_direct (D : Mesh) (x y : ℕ → ℝ) :
    Eval reg (corr D x y) (gridSum (fun a b => -(J a b)) D x y) :=
  eval_grid (K:=J) reg_linear direct D x y

theorem eval_ref (D : Mesh) (x y : ℕ → ℝ) :
    Eval refK (corr D x y) (gridSum (fun a b => -(Jplus a b)) D x y) :=
  eval_grid (K:=Jplus) ref_linear far D x y

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms eval_grid
#print axioms eval_direct
#print axioms eval_ref
