import FullInvert
import FullCred
import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

theorem forward (hp : p.val=3) (ht : 0≤t) (hz : VExact p.val z (t/3))
    (hw : hex.Root ω) (F : Spectral.Flag) (hne : F.pivot (hex.row ω z) ≠ 0)
    (hs : JBound (F.slope (hex.row ω z)) 0 (min 0 g)) :
    JExact (z^3) t (min (min 0 g) (-1/2) + 1/2 + 2*t/3) := by
  have hj := invert hw hz (by linarith) (min_le_left ..) F hne hs
  rw [show hex.vd p.val=1/2 by norm_num [vd,wild,Shape.n,hp],← neg_div] at hj
  have hv := hz.pow 3
  rw [Nat.cast_ofNat,show 3*(t/3)=t by ring] at hv
  refine ⟨hv,fun j => ?_⟩
  have e := (j.proxy hz.bound).pow 3
  norm_num only [Nat.cast_ofNat,Nat.reduceSub] at e ⊢
  apply (e.der_iff (by linarith [min_le_right (min 0 g) ((-1:ℝ)/2)])).mpr
  have k := ((coeff3 hp).val.coe.bound.mul (hz.coe.pow 2).bound).mul (hj.der j)
  norm_num [PadicComplex.coe_eq,map_ofNat] at k ⊢
  exact k.mono (by linarith)

theorem corr_zero (hw : hex.Root ω) (hz : VBound p.val z 0) (ha : VExact p.val (1-z) 0) :
    hex.corr ω z=0 := by
  have hv : VBound p.val (hex.vel ω*z) 0 := by simpa using hw.jet_vel.val.mul hz
  have h₁ : ‖hex.row ω z 1‖ ≤ 1 := by
    simpa [VBound,row_one] using hw.padicUnit.bound.add hv
  have h₀ : ‖hex.row ω z 0‖ = 1 := by simpa [VExact,row_zero] using ha
  rw [Shape.corr, max_eq_left (by simpa [VBound] using hz : ‖z‖≤1),
    h₀,max_eq_left h₁,sub_self]

end
end Full366
#print axioms Full366.forward
#print axioms Full366.corr_zero
