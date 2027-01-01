import BZ77Ratio
namespace Erdos366.DriftGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.SameGate
open scoped Classical Topology

/-- In affine coordinates at the midpoint the rotated slope is u/(1-cu).
The quadratic error matters here, unlike the coarser one-third rule. -/
theorem endpoint {c u η : ℝ} (hc : |c| ≤ 1) (hu : |u| ≤ 2*η)
    (hη : 0 < η) (hl : η ≤ 1/64) :
    c*u < 1 ∧ |(rot c u-c)/(1+c^2) - u| ≤ 2*u^2 := by
  have t : |c*u| ≤ 2*η := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hc (abs_nonneg u)]
  have den : 1/2 ≤ 1-c*u := by linarith [le_abs_self (c*u)]
  have pos : 0 < 1-c*u := by linarith
  have hc' : 0 < 1+c^2 := by positivity
  have e : (rot c u-c)/(1+c^2) - u = c*u^2/(1-c*u) := by
    unfold rot
    field_simp
    ring
  refine ⟨by linarith,?_⟩
  rw [e,abs_div,abs_of_pos pos,abs_mul,abs_of_nonneg (sq_nonneg u),div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg u),
    mul_le_mul_of_nonneg_right den (sq_nonneg u)]

theorem frame_bound {c u v y η B : ℝ} (hc : |c| ≤ 1) (hη : 0 < η) (hl : η ≤ 1/64)
    (hu : |u| ≤ 2*η) (hv : |v| ≤ 2*η)
    (hy : arctan c + arctan u ≤ arctan y ∧ arctan y ≤ arctan c + arctan v)
    (hB : 2*u^2 ≤ B) (hC : 2*v^2 ≤ B) :
    u-B ≤ (y-c)/(1+c^2) ∧ (y-c)/(1+c^2) ≤ v+B := by
  obtain ⟨a,b⟩ := endpoint hc hu hη hl
  obtain ⟨k,l⟩ := endpoint hc hv hη hl
  have x : rot c u ≤ y := by
    rw [← arctan_le_arctan_iff,rot,← arctan_add a]
    exact hy.1
  have z : y ≤ rot c v := by
    rw [← arctan_le_arctan_iff,rot,← arctan_add k]
    exact hy.2
  constructor
  · exact le_trans (by linarith [(abs_le.mp b).1] :
      u-B ≤ (rot c u-c)/(1+c^2)) (div_le_div_of_nonneg_right (sub_le_sub_right x c) (by positivity))
  · exact le_trans (div_le_div_of_nonneg_right (sub_le_sub_right z c) (by positivity))
      (by linarith [(abs_le.mp l).2])

theorem child_bound {η z x : ℝ} {J K : Sector} (hc : |mid J| ≤ 1)
    (hη : 0 < η) (hl : η ≤ 1/64) (hz : |z| = η)
    (h : Child η z J K) (hx : x ∈ K) :
    |(x-mid J)/(1+mid J^2) - z| ≤ 9*η^2 := by
  have l : |z-η^2/2| ≤ 2*η := by
    nlinarith [abs_sub z (η^2/2),abs_of_nonneg (show 0 ≤ η^2/2 by positivity)]
  have r : |z+η^2/2| ≤ 2*η := by
    nlinarith [abs_add_le z (η^2/2),abs_of_nonneg (show 0 ≤ η^2/2 by positivity)]
  have sq (u : ℝ) (hu : |u| ≤ 2*η) : 2*u^2 ≤ 8*η^2 := by
    nlinarith [sq_le_sq.mpr (hu.trans (le_abs_self _))]
  obtain ⟨a,b⟩ := Sector.mem_iff.mp hx
  have H := frame_bound (y := x) hc hη hl l r (by
    rw [mid_angle,← h.1,← h.2]
    exact ⟨arctan_mono a,arctan_mono b⟩) (sq _ l) (sq _ r)
  exact abs_le.mpr ⟨by linarith [H.1,sq_nonneg η],by linarith [H.2,sq_nonneg η]⟩

theorem center_bound {η y : ℝ} {J : Sector} (hc : |mid J| ≤ 1)
    (hη : 0 < η) (hl : η ≤ 1/64)
    (h : Window (η^2/2) J) (hy : y ∈ J) :
    |(y-mid J)/(1+mid J^2)| ≤ η^2 := by
  let a := η^2/2
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1/4 := by unfold a; nlinarith
  have hm : a ≤ 2*η := by unfold a; nlinarith
  obtain ⟨θ,t,k,l⟩ := h
  have span : arctan J.hi - arctan J.lo ≤ 2 * arctan a := by
    rw [l,k,add_sub_add_left_eq_sub]
    exact angle_span ha (by linarith) t
  obtain ⟨u,v⟩ := Sector.mem_iff.mp hy
  have H := frame_bound (y := y) hc hη hl
    (show |(-a)| ≤ 2*η by rwa [abs_neg,abs_of_pos ha])
    (show |a| ≤ 2*η by rwa [abs_of_pos ha])
    (by rw [mid_angle,arctan_neg];constructor <;> linarith [arctan_mono u,arctan_mono v])
    (show 2*(-a)^2 ≤ a by nlinarith) (show 2*a^2 ≤ a by nlinarith)
  unfold a at H
  exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩

/-- Use actual slopes in the common frame at every fork. -/
theorem both_steps {η x y z : ℝ} {J B C : Sector}
    (hη : 0 < η) (hl : η ≤ 1/64) (hj : J ≤ ambient)
    (h : Window (η^2/2) J) (l : Child η (-η) J B) (r : Child η η J C)
    (hx : x ∈ B) (hy : y ∈ J) (hz : z ∈ C) :
    Step η ((z-y)/(z-x)) ∧ Step η ((y-x)/(z-x)) := by
  have hc : |mid J| ≤ 1 := by
    obtain ⟨a,b⟩ := Sector.le_iff.mp hj
    obtain ⟨c,d⟩ := Sector.mem_iff.mp (mid_inside J)
    exact abs_le.mpr ⟨a.trans c,d.trans b⟩
  exact affine_step hη hl (by positivity : 0 < 1+mid J^2)
    (by simpa only [sub_neg_eq_add] using
      child_bound hc hη hl (by rw [abs_neg,abs_of_pos hη]) l hx)
    (center_bound hc hη hl h hy)
    (child_bound hc hη hl (abs_of_pos hη) r hz)

end
end Erdos366.DriftGate
