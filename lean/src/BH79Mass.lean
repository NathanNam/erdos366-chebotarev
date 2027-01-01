import BH79Scale

namespace Erdos366.SiteGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.GateExpansion Erdos366.BaseChange
open Erdos366.FreshGate Erdos366.ReplaceGate
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}

variable {R t z : ℝ}

theorem mass_upper (I : Sector) : I.mass ≤ (I.hi-I.lo)/2 := by
  obtain ⟨x,_,e⟩ := I.mass_mvt
  rw [e]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr I.lt.le) (by norm_num)
    (le_mul_of_one_le_right (by norm_num)
      (one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith))))

theorem Scale.denominator (s : Scale R d) (hx : |z| ≤ 2*(R*d)) :
    Real.sqrt (1+z^2)^3 ≤ 1+d := by
  have p := s.pos
  have hd := s.bounds.2.2.1
  have r := s.two
  have rd : 64*R^2*d ≤ 1/100 := s.tiny
  have h : z^2 ≤ d/10 := by
    have sq := pow_le_pow_left₀ (abs_nonneg z) hx 2
    rw [sq_abs] at sq
    linarith only [sq,mul_le_mul_of_nonneg_right rd p.le,p]
  let y := Real.sqrt (1+z^2)
  have hy : 1 ≤ y := Real.one_le_sqrt.mpr (by nlinarith)
  have e : y^2 = 1+z^2 := Real.sq_sqrt (by positivity)
  have u : y-1 ≤ d/10 := by nlinarith
  have v : y^2+y+1 ≤ 7 := by linarith
  change y^3 ≤ 1+d
  linarith [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hy)]

theorem Scale.inner (s : Scale R d) (hz : |z| ≤ R*d+d) :
    shareMass R d ≤ (strip z (core R d) s.widths.2.2.1).mass := by
  obtain ⟨_,w,p,k⟩ := s.widths
  obtain ⟨x,hx,e⟩ := (strip z (core R d) p).mass_mvt
  change z-core R d ≤ x ∧ x ≤ z+core R d at hx
  have hp := s.pos
  have h : |x| ≤ 2*(R*d) := by
    rw [abs_le] at hz ⊢
    constructor <;> nlinarith [s.two]
  rw [e]
  change (1-d)*core R d ≤ (z+core R d-(z-core R d))/(2*Real.sqrt (1+x^2)^3)
  rw [le_div_iff₀ (by positivity)]
  have hd := s.bounds.2.2.1
  have den := s.denominator h
  have eq : (1-d)*Real.sqrt (1+x^2)^3 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right eq p.le]

theorem cut_out (I : Sector) {m : ℝ} (p : 0 < m) (e : m ≤ I.mass) :
    ∃ J : Sector, J ≤ I ∧ J.mass = m := by
  have co : Continuous axis := by unfold axis; fun_prop (disch := intro; positivity)
  let f (x : ℝ) := (axis x-axis I.lo)/2
  have u : f I.hi = I.mass := (Sector.mass_eq I).symm
  obtain ⟨x,⟨l,r⟩,h⟩ := intermediate_value_Icc I.lt.le
    (show Continuous f by unfold f; fun_prop).continuousOn
    (show m ∈ Set.Icc (f I.lo) (f I.hi) from ⟨by simpa [f] using p.le,u.symm ▸ e⟩)
  have lt : I.lo < x := lt_of_le_of_ne l (by intro w; rw [← w] at h; simp [f] at h; linarith)
  let J : Sector := ⟨I.lo,x,lt⟩
  exact ⟨J,Sector.le_iff.mpr ⟨le_rfl,r⟩, (Sector.mass_eq J).trans h⟩


end
end Erdos366.SiteGate
