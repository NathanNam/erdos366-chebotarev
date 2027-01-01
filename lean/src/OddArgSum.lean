import OddArgBase
namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "EZ" => QuadraticAlgebra ℤ (-1) (-1)
open Finset
open scoped QuadraticAlgebra

theorem slot_sum (t a b : ℤ) (R : EZ) (p : ℕ) :
    slot t (((a:EZ)+b*R)^p) =
    ∑ i ∈ range (p+1), (p.choose i : ℤ) * b^i * a^(p-i) * slot t (R^i) := by
  rw [add_comm,add_pow,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (b*R)^i * (a:EZ)^(p-i) * ↑(p.choose i) =
    (((↑(p.choose i):ℤ)*b^i*a^(p-i):ℤ):EZ) * R^i by push_cast; ring]
  rw [slot_mul]

theorem slot_sign {t a b : ℤ} {R : EZ} {p : ℕ} (h : slot t (R^p)=0)
    (he : slot t (((a:EZ)+b*R)^p)=1) : a=1 ∨ a= -1 := by
  have hd := sub_dvd_pow_sub_pow ((a:EZ)+b*R) (b*R) p
  rw [add_sub_cancel_right] at hd
  obtain ⟨c,hc⟩ := hd
  have ha := congrArg (slot t) hc
  rw [map_sub,he,mul_pow,← Int.cast_pow,slot_mul,h,mul_zero,sub_zero,slot_mul] at ha
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,ha⟩)

theorem slot_first {p : ℕ} (hp : Nat.Prime p) (h5 : 5≤p)
    {t a b : ℤ} {R : EZ} (h : slot t (R^p)=0)
    (he : slot t (((a:EZ)+b*R)^p)=1) : a=1 := by
  rcases slot_sign h he with ha|ha
  · exact ha
  have ho := hp.odd_of_ne_two (by omega)
  have hd : (p:ℤ) ∣ 1-a^p := by
    rw [← he,slot_sum,sum_range_succ']
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,
      slot_value,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,mul_zero,sub_zero,mul_one,
      add_sub_cancel_right]
    apply dvd_sum
    intro i hi
    have hi' := mem_range.mp hi
    by_cases e : i+1=p
    · rw [e,← slot_value,h,mul_zero]
      exact dvd_zero _
    have hd' := hp.dvd_choose_self (Nat.succ_ne_zero i) (show i+1<p by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd') _) _) _
  rw [ha,ho.neg_one_pow] at hd
  have hz := Nat.le_of_dvd (show 0<(1-(-1):ℤ).natAbs by decide)
    (Int.natAbs_dvd_natAbs.mpr hd)
  omega

end Odd366
#print axioms Odd366.slot_sum
#print axioms Odd366.slot_first
