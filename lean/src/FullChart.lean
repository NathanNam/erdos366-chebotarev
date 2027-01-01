import FullInvert
import FullNear

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

def chart {K : Type*} [Field K] (ω z : K) := 2 * (hex.row ω z 1 / hex.row ω z 0) + 1

theorem chart_eq (_hw : hex.Root ω) (ha : VExact p.val (1-z) 0) :
    chart ω z = hex.det ω * (1+z)/(1-z) := by
  have e := ha.ne
  rw [chart,row_zero,row_one]
  have ht : hex.vel ω=ω+1 := by norm_num [vel,Shape.e]
  rw [Shape.det,ht]
  field_simp
  ring

theorem chart_val (hp : p.val=3) (hw : hex.Root ω) (hz : VExact p.val z 0)
    (ha : VExact p.val (1-z) 0) : VBound p.val (chart ω z) (1/2) := by
  rw [chart_eq hw ha]
  have hv := hw.val_det
  rw [show hex.vd p.val = 1/2 by norm_num [vd,wild,Shape.n,hp]] at hv
  simpa using (hv.bound.mul (VExact.one.bound.add hz.bound)).div ha

theorem chart_jet (hw : hex.Root ω) (hz : VExact p.val z 0)
    (ha : VExact p.val (1-z) 0) (hg : g ≤ 0)
    (F : Spectral.Flag) (hne : F.pivot (hex.row ω z) ≠ 0)
    (hs : JBound (F.slope (hex.row ω z)) 0 g) : JBound (chart ω z) 0 g := by
  let U := F.pivot (hex.row ω z)
  have hU : VBound p.val U 0 := by
    have hv : VBound p.val (hex.vel ω * z) 0 := by simpa using hw.jet_vel.val.mul hz.bound
    have h₁ := hw.padicUnit.bound.add hv
    unfold U
    rw [Spectral.Flag.pivot, row_zero, row_one]
    simpa only [zero_add] using (ha.bound.mul (JBound.intCast (F.β 1)).val).sub
      (h₁.mul (JBound.intCast (F.β 0)).val)
  have a := coords F hne hg hs 0
  have b := coords F hne hg hs 1
  have e : VExact p.val (hex.row ω z 0 / U) 0 := by
    refine le_antisymm a.val ?_
    rw [row_zero, ← ha, norm_div]
    exact le_div_iff₀ (norm_pos_iff.mpr (show U ≠ 0 from hne)) |>.mpr
      (mul_le_of_le_one_right (norm_nonneg _) (by simpa [VBound] using hU))
  have hd := b.div (a.exact e)
  rw [div_div_div_cancel_right₀ hne] at hd
  have h : JBound (hex.row ω z 1 / hex.row ω z 0) 0 g := by simpa using hd
  have t : JBound (2:PadicAlgCl p.val) 0 0 := by simpa using JBound.natCast (p:=p.val) 2
  exact ((t.mul h).mono (by norm_num) (by simpa using hg)).add (JExact.one.bound.mono le_rfl hg)

theorem chart_square (hw : hex.Root ω) (ha : VExact p.val (1-z) 0) :
    (1-z)^2*((chart ω z)^2-3) = -6*(z^2+1) := by
  have e := ha.ne
  rw [chart_eq hw ha, div_pow, mul_pow]
  have hv : (hex.det ω)^2 = -3 := by
    norm_num [Shape.Root, Shape.det, vel, Shape.e] at hw ⊢
    linear_combination 4*hw
  rw [hv]
  field_simp
  ring

end
end Full366
#print axioms Full366.chart_eq
#print axioms Full366.chart_val
#print axioms Full366.chart_jet
#print axioms Full366.chart_square
