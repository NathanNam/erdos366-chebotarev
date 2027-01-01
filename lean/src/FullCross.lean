import FullPrime
import FullTransfer
import FullSlope
import FullDet
import FullPenalty

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

open Spectral Real

theorem no_extra (hp : 3 < p.val) (ha : (n+1).factorization p.val=3)
    (hsq : Y^2=-(n:PadicAlgCl p.val)) (b : Bool)
    (eq : (w-ε b)*(w+3*ε b)^3=8*(Y+ε b)*w^3)
    (hw : JExact w 0 0) (hd : JBound (w-ε b) 3 d) : d ≤ 2 := by
  have h := exact_three hp ha (transfer hp hsq b eq hw (recovery hp hsq ha) hd)
  exact (min_le_iff.mp h).resolve_left (by norm_num)

theorem cross_target {x : PadicAlgCl p.val} (hw : hex.Root ω)
    (hv : hex.vd p.val=0) (hz : JBound z 0 0) (F : Flag)
    (hf : F.FitsLocal (hex.row ω z)) (hx : JBound (z-x) 3 2) :
    VBound p.val (F.cross (hex.row ω x)) (min (F.c / log p.val) 3) := by
  have h := hf.2.val.mul (integral_pivot hw hv hz F).val
  rw [Flag.slope, div_mul_cancel₀ _ hf.1,add_zero] at h
  have hw' := ((JBound.intCast (F.α 0)).val.mul hw.jet_vel.val)
  rw [zero_add] at hw'
  have hu := (hw'.add (JBound.intCast (F.α 1)).val).mul hx.val
  rw [zero_add] at hu
  apply (h.sub_min hu).congr
  simp only [Flag.cross,row_zero,row_one]
  ring

/-- All positive certificates of width at most four obey the same
    depth and derivative ceilings at an exact order-three prime. -/
theorem flag_limits (hp : 3<p.val) (ha : (n+1).factorization p.val=3)
    (hsq : Y^2=-(n:PadicAlgCl p.val)) (b : Bool)
    (eq : (w-ε b)*(w+3*ε b)^3=8*(Y+ε b)*w^3)
    (hw : JExact w 0 0) (ht : JExact (w-ε b) 3 2)
    (hω : hex.Root ω) (he : z^3=w) (F : Flag)
    (hf : F.FitsLocal (hex.row ω z)) (hpen : hex.penalty F < log 4) :
    F.c ≤ 3*log p.val ∧ F.d ≤ 2*log p.val := by
  have hl := log_prime_pos p.val
  have hdc := div_le_div_of_nonneg_right F.d_le hl.le
  rw [← div_le_iff₀ hl,← div_le_iff₀ hl]
  by_cases hc : F.c/log p.val ≤ 2
  · exact ⟨by linarith,hdc.trans hc⟩
  have hwild : hex.wild p.val=0 := by simp [wild,Shape.n,show p.val≠3 by omega]
  have hv : hex.vd p.val=0 := by simp [vd,hwild]
  have hn := hex.val_n p.val
  rw [hwild] at hn
  have hz : JExact (z^hex.n) 0 (0-0) := by rw [Shape.n,he,sub_zero]; exact hw
  have hz' : JBound z 0 0 := by simpa using (hz.of_pow hn).bound
  have hr : JBound (z^hex.n-ε b) 3 (3-1) := by
    rw [Shape.n,he,show (3:ℝ)-1=2 by norm_num]
    exact ht.bound
  obtain ⟨x,G,M,T,hx⟩ := exists_near_target hω hr (by rw [hwild];norm_num)
  rw [hwild,sub_zero,show (3:ℝ)-1=2 by norm_num] at hx
  have cross := aligned hp T (target_small G b T.penalty) (small_coords F hpen)
    (lt_min (lt_of_not_ge hc) (by norm_num)) (cross_target hω hv hz' F hf hx)
  have k := marked_slope hp hω T.pow hx hdc F cross hf.1 hf.2
  rw [he] at k
  exact ⟨ht.val.bound_iff.mp k.val,no_extra hp ha hsq b eq hw (k.tighten ht.val.bound)⟩

end
end Full366
#print axioms Full366.no_extra
#print axioms Full366.cross_target
#print axioms Full366.flag_limits
