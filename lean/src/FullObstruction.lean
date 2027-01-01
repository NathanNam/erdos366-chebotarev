import FullChart
import FullUnit
import FullCancel

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

/-- The unit root is the case where the inverse map alone could lose precision.
Here the square of the normalized slope cannot have positive derivative precision. -/
theorem obstruction (hp : p.val=3) (hw : hex.Root ω) (hz : JExact z 0 (-1))
    {k : ℕ} (h : JBound ((z^3)^2+1+3*(k:PadicAlgCl p.val)) 2 1)
    (hj : JBound ((chart ω z)^2) 1 d) (hd : 0<d) : False := by
  have hr := root_near hp hz.val h
  have ha := unit_A hp hz.val hr
  have ht := chart_square hw ha
  have hdiff : VBound p.val ((chart ω z)^2-3) (4/3) := by
    apply (ha.pow 2).cancel_left
    rw [ht]
    exact ((six hp).val.neg.bound.mul hr).mono (by norm_num)
  have hz2 : JBound (z^2) 0 (-1) := by
    rw [pow_two]
    exact (hz.bound.mul hz.bound).mono (by norm_num) (by norm_num)
  have ha' : JBound (1:PadicAlgCl p.val) 0 (-1) := JExact.one.bound.mono (by norm_num : (0:ℝ)≤0) (by norm_num : (-1:ℝ)≤0)
  have hu := ha'.sub hz.bound
  have hc : JBound (z^2*(1-z)^2) 0 (-1) := by
    rw [sq (1-z)]
    exact (hz2.mul (hu.mul hu)).mono (by norm_num) (by norm_num)
  have e := cube_jet hp ((hz2.add ha').tighten hr)
  have t2 : JBound (2:PadicAlgCl p.val) 0 0 := by simpa using JBound.natCast (p:=p.val) 2
  refine cancel_three hp hc (unit_c hp hz.val hr (2*k)) hj hd hdiff
    (e:=2/3) ?_ (by norm_num)
  rw [mul_assoc (z^2),ht,Nat.cast_mul,Nat.cast_ofNat]
  rw [show z^2*(-6*(z^2+1))+3*(2*(k:PadicAlgCl p.val)) =
    2*(((z^3)^2+1+3*k)-(z^2+1)^3) by ring]
  exact (t2.mul (h.sub_min e)).mono (by norm_num) (by norm_num)

theorem unit_cap (hp : p.val=3) (hw : hex.Root ω) (hz : VExact p.val z 0)
    {k : ℕ} (h : JBound ((z^3)^2+1+3*(k:PadicAlgCl p.val)) 2 1)
    (F : Spectral.Flag) (hne : F.pivot (hex.row ω z) ≠ 0)
    (hs : JBound (F.slope (hex.row ω z)) 0 (min 0 g)) : g ≤ -1/2 := by
  by_contra! high
  have hmin : -1/2 < min 0 g := lt_min (by norm_num) high
  have hj := invert hw hz le_rfl (min_le_left 0 g) F hne hs
  have hv : hex.vd p.val=1/2 := by norm_num [vd,wild,Shape.n,hp]
  rw [hv] at hj
  have ha := unit_A hp hz (root_near hp hz h)
  have ht := (chart_jet hw hz ha (min_le_left 0 g) F hne hs).tighten (chart_val hp hw hz ha)
  have hle : (-1:ℝ) ≤ min (min 0 g) (-(1/2)) - 1/2 := by
    rw [min_eq_right (show -(1/2:ℝ) ≤ min 0 g by linarith)]
    norm_num
  refine obstruction hp hw (hj.mono hle) h (d:=1/2+min 0 g) ?_ (by linarith)
  rw [pow_two]
  exact (ht.mul ht).mono (by norm_num) (le_min (by linarith) (by linarith))

end
end Full366
#print axioms Full366.obstruction
#print axioms Full366.unit_cap
