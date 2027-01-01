import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OAI.NumberTheory.Beal.Spectral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {p : Nat.Primes} {ω x z : PadicAlgCl p.val} {b : Bool} {c d : ℝ}

theorem integral_pivot (hw : hex.Root ω) (hv : hex.vd p.val = 0)
    (hz : JBound z 0 0) (F : Spectral.Flag) : JBound (F.pivot (hex.row ω z)) 0 0 := by
  have hω := hw.jet.bound
  have hvel := hw.jet_vel
  rw [hv,neg_zero] at hω hvel
  have ht : JBound (hex.vel ω * z) 0 0 := by simpa using hvel.mul hz
  rw [Flag.pivot,row_zero,row_one]
  have h₁ := (JExact.one.bound.sub hz).mul (JBound.intCast (F.β 1))
  have h₂ := (hω.add ht).mul (JBound.intCast (F.β 0))
  simpa using h₁.sub h₂

private theorem cross_identity (F : Spectral.Flag) (hF : F.cross (hex.row ω x)=0)
    (z : PadicAlgCl p.val) :
    F.pivot (hex.row ω x) * F.cross (hex.row ω z) = hex.det ω * (z-x) := by
  have a := F.coords (hex.row ω x) 0
  have c := F.coords (hex.row ω x) 1
  rw [hF,zero_mul,add_zero,row_zero] at a
  rw [hF,zero_mul,add_zero,row_one] at c
  rw [Flag.cross,row_zero,row_one,Shape.det,mul_sub,← mul_assoc,
      ← mul_assoc (F.pivot (hex.row ω x)),← a,← c]
  ring

/-- At a tame marked direction the derivative precision of the slope
    passes to the cubic difference with no loss. -/
theorem marked_slope (hp : 3<p.val) (hw : hex.Root ω) (hx : x^3=ε b)
    (hz : JBound (z-x) 3 2) (hd : d≤c) (F : Spectral.Flag)
    (hF : F.cross (hex.row ω x)=0) (hne : F.pivot (hex.row ω z) ≠ 0)
    (hs : JBound (F.slope (hex.row ω z)) c d) :
    JBound (z^3-ε b) c d := by
  have hwild : hex.wild p.val = 0 := by simp [wild,Shape.n,show p.val ≠ 3 by omega]
  have hv : hex.vd p.val = 0 := by simp [vd,hwild]
  have hn := hex.val_n p.val
  rw [hwild] at hn
  have hpw : JExact (x^hex.n) 0 (0-0) := by
    rw [Shape.n,hx,sub_self]
    exact exact_eps p.val b
  have hxi : JBound x 0 0 := by simpa using (hpw.of_pow hn).bound
  have hzi : JBound z 0 0 := by
    simpa using hxi.add (hz.mono (by norm_num) (by norm_num))
  have hdet : JExact (hex.det ω) 0 0 := by
    have v := hw.val_det
    rw [hv] at v
    have j := hw.jet.bound.add hw.jet_vel
    rw [hv,neg_zero] at j
    exact j.exact v
  have hcross : JBound (F.cross (hex.row ω z)) c d := by
    have k := hs.mul (integral_pivot hw hv hzi F)
    rw [Flag.slope,div_mul_cancel₀ _ hne] at k
    simpa [min_eq_right hd,min_eq_left hd] using k
  have hdiff : JBound (z-x) c d := by
    have k := ((integral_pivot hw hv hxi F).mul hcross).div hdet
    rw [cross_identity F hF,mul_div_cancel_left₀ _ hdet.val.ne] at k
    simpa [min_eq_right hd,min_eq_left hd] using k
  have hzz : JBound (z^2) 0 0 := by simpa [pow_two] using hzi.mul hzi
  have hzx : JBound (z*x) 0 0 := by simpa using hzi.mul hxi
  have hxx : JBound (x^2) 0 0 := by simpa [pow_two] using hxi.mul hxi
  have hsum := (hzz.add hzx).add hxx
  have hc : JBound ((z-x)*(z^2+z*x+x^2)) c d := by simpa [min_eq_right hd] using hdiff.mul hsum
  rw [← hx,show z^3-x^3=(z-x)*(z^2+z*x+x^2) by ring]
  exact hc

end
end Full366
#print axioms Full366.integral_pivot
#print axioms Full366.marked_slope
