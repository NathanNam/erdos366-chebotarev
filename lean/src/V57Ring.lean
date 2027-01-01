import N57Source
import Mathlib.Topology.ContinuousMap.Algebra
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

structure ClosedRing (X : Type) [TopologicalSpace X] where
  sub : Subring C(X,ℂ)
  closed : IsClosed (sub : Set C(X,ℂ))
  constants : ∀ z : ℂ, ContinuousMap.const X z ∈ sub

variable {X : Type} [TopologicalSpace X] {A : ClosedRing X}
variable {f g : X → ℂ}

def Ap (A : ClosedRing X) (f : X → ℂ) : Prop :=
  ∃ u : C(X,ℂ), u ∈ A.sub ∧ ∀ x, u x = f x

theorem ap_mem {u : C(X,ℂ)} : Ap A (fun x => u x) ↔ u ∈ A.sub := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact (show v = u from ContinuousMap.ext he) ▸ hv
  exact fun h => ⟨u,h,fun _ => rfl⟩

theorem ap_cont (h : Ap A f) : Continuous f := by
  obtain ⟨u,_,hu⟩ := h
  rw [← funext hu]
  exact u.continuous

theorem ap_const (c : ℂ) : Ap A (fun _ => c) :=
  ⟨_,A.constants c,fun _ => rfl⟩

theorem ap_add (hf : Ap A f) (hg : Ap A g) : Ap A (fun x => f x + g x) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨u+v,A.sub.add_mem hu hv,fun x => congrArg₂ (· + ·) (eu x) (ev x)⟩

theorem ap_sub (hf : Ap A f) (hg : Ap A g) : Ap A (fun x => f x - g x) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨u-v,A.sub.sub_mem hu hv,fun x => congrArg₂ (· - ·) (eu x) (ev x)⟩

theorem ap_mul (hf : Ap A f) (hg : Ap A g) : Ap A (fun x => f x * g x) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨u*v,A.sub.mul_mem hu hv,fun x => congrArg₂ (· * ·) (eu x) (ev x)⟩

theorem ap_sum {ι : Type} {a : ι → X → ℂ} (s : Finset ι) (ha : ∀ i, Ap A (a i)) :
    Ap A (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ap_const (A := A) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ap_add (ha i) ih

theorem ap_mean {ι : Type} [Fintype ι] {a : ι → X → ℂ} (ha : ∀ i, Ap A (a i)) :
    Ap A (fun x => Noise.mean (fun i => a i x)) :=
  ap_mul (ap_const _) (ap_sum _ ha)

end
end Erdos366.Phase
