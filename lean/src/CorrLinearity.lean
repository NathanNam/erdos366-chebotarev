import CorrBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

abbrev Operator := (ℝ → ℝ) → ℝ → ℝ
def LinearTest (T : Operator) : Prop :=
  (∀ (f g : ℝ → ℝ) u, T (fun r => f r + g r) u = T f u + T g u) ∧
  (∀ (c : ℝ) (f : ℝ → ℝ) u, T (fun r => c * f r) u = c * T f u)
theorem reg_linear : LinearTest reg := by
  constructor <;> intros <;> unfold reg <;> ring
theorem ref_linear : LinearTest refK := by
  constructor <;> intros <;> unfold refK <;> ring

def Eval (T : Operator) (p : ℝ → ℝ) (x : ℝ) : Prop :=
  IntervalIntegrable (T p) volume 0 1 ∧ (∫ u in (0:ℝ)..1, T p u) = x
variable {T : Operator} {f g : ℝ → ℝ} {x y : ℝ}

theorem Eval.plus (h : Eval T f x) (hl : LinearTest T) (k : Eval T g y) :
    Eval T (fun u => f u + g u) (x+y) := by
  have e : T (fun r => f r + g r) = fun r => T f r + T g r := funext (hl.1 f g)
  unfold Eval
  rw [e, intervalIntegral.integral_add h.1 k.1,h.2,k.2]
  exact ⟨h.1.add k.1,rfl⟩

theorem Eval.scale (h : Eval T f x) (hl : LinearTest T) (c : ℝ) :
    Eval T (fun u => c * f u) (c*x) := by
  have e : T (fun r => c * f r) = fun r => c * T f r := funext (hl.2 c f)
  unfold Eval
  rw [e,intervalIntegral.integral_const_mul,h.2]
  exact ⟨h.1.const_mul _,rfl⟩

theorem Eval.minus (h : Eval T f x) (hl : LinearTest T) (k : Eval T g y) :
    Eval T (fun u => f u - g u) (x-y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.plus hl (k.scale hl (-1))

theorem eval_sum (hl : LinearTest T) {N : ℕ} (p : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (h : ∀ i, i < N → Eval T (p i) (r i)) :
    Eval T (fun u => ∑ i ∈ range N, p i u) (∑ i ∈ range N, r i) := by
  induction N with
  | zero =>
    have e : T (fun _ => 0) = fun _ => 0 := by
      ext u
      simpa using hl.2 0 (fun _ => 0) u
    simp [Eval,e]
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).plus hl (h n (by omega))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms reg_linear
#print axioms ref_linear
#print axioms Eval.plus
#print axioms Eval.scale
#print axioms Eval.minus
#print axioms eval_sum
