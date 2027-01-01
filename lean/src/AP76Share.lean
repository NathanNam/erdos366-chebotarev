import AP76Mask

namespace Erdos366.Nested
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {B C J : Sector} {h : ℝ}

/-- On the common slope line, both equilibrium weights at every point
of the output sector are at least one third. Inputs are ordered here. -/
def Shares (B C J : Sector) : Prop :=
  B.hi < J.lo ∧ J.hi < C.lo ∧
  ∀ l ∈ B, ∀ m ∈ J, ∀ r ∈ C, 1/3 ≤ (r-m)/(r-l) ∧ 1/3 ≤ (m-l)/(r-l)

/-- Each of the two affine sites works for the entire output sector. -/
theorem share_sites (g : Shares B C J) (hh : 0 ≤ h) :
    ∃ P Q : Plane,
      (∀ t ∈ B, temp t P ≤ h) ∧ (∀ t ∈ C, temp t P ≤ 0) ∧
      (∀ t ∈ B, temp t Q ≤ 0) ∧ (∀ t ∈ C, temp t Q ≤ h) ∧
      (∀ t ∈ J, h/3 ≤ temp t P) ∧ (∀ t ∈ J, h/3 ≤ temp t Q) := by
  obtain ⟨hl,hr,hs⟩ := g
  have dl : 0 < C.lo - B.lo := by linarith [B.lt,J.lt]
  have dr : 0 < C.hi - B.hi := by linarith [C.lt,J.lt]
  let u := h/(C.lo - B.lo)
  let v := h/(C.hi - B.hi)
  let P : Plane := !₂[-u,u*C.lo]
  let Q : Plane := !₂[v,-v*B.hi]
  have ep (t : ℝ) : temp t P = u*(C.lo-t) := by simp [P,temp]; ring
  have eq (t : ℝ) : temp t Q = v*(t-B.hi) := by simp [Q,temp]; ring
  have hu : 0 ≤ u := div_nonneg hh dl.le
  have hv : 0 ≤ v := div_nonneg hh dr.le
  have u₁ : u*(C.lo-B.lo) = h := div_mul_cancel₀ _ dl.ne'
  have v₁ : v*(C.hi-B.hi) = h := div_mul_cancel₀ _ dr.ne'
  refine ⟨P,Q,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [ep]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (Sector.mem_iff.mp ht).1) hu).trans_eq u₁
  · intro t ht
    rw [ep]
    exact mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr (Sector.mem_iff.mp ht).1)
  · intro t ht
    rw [eq]
    exact mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr (Sector.mem_iff.mp ht).2)
  · intro t ht
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub (Sector.mem_iff.mp ht).2 le_rfl) hv).trans_eq v₁
  · intro t ht
    have hl' := (hs B.lo ⟨le_rfl,B.lt.le⟩ t ht C.lo ⟨le_rfl,C.lt.le⟩).1
    rw [ep]
    calc
      h/3 = h*(1/3) := by ring
      _ ≤ h*((C.lo-t)/(C.lo-B.lo)) := mul_le_mul_of_nonneg_left hl' hh
      _ = _ := by unfold u; ring
  · intro t ht
    have hr' := (hs B.hi ⟨B.lt.le,le_rfl⟩ t ht C.hi ⟨C.lt.le,le_rfl⟩).2
    rw [eq]
    calc
      h/3 = h*(1/3) := by ring
      _ ≤ h*((t-B.hi)/(C.hi-B.hi)) := mul_le_mul_of_nonneg_left hr' hh
      _ = _ := by unfold v; ring

end
end Erdos366.Nested
