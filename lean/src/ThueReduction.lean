import ThueReflect
import ThueSector
import ThueGrid
import ThueApply

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

theorem reduce (cert : Covered 0 105) : Small := by
  intro u m c t hu hm hb hc ht h8 eq
  have h6 := square_six (d:=m) (c:=c) (t:=t) hu
    (eq.trans (mul_right_comm c _ _))
  have hodd : ¬(2:ℤ) ∣ (t:ℤ) := by omega
  obtain ⟨r,s,x,y,hr,hs,hn,hg,hN,hx,hxy,hM,hf⟩ :=
    normalized hu (by omega : 1<m) hc eq
  have hmin : 65≤y := by
    by_contra! h
    have h1 : y≤64 := by omega
    have h2 := pow_le_pow_left₀ (show 0≤y by omega) h1 2
    have h3 := mul_le_mul_of_nonneg_left hxy hx
    have h4 : (4099:ℤ) ≤ m := by omega
    nlinarith only [h2,h3,hM,h4]
  have hmax : y≤2^52 := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2^52) h.le 2
    have h2 : (m:ℤ) ≤ 2^102 := by exact_mod_cast hb
    nlinarith only [h1,h2,hM,sq_nonneg (2*x-y)]
  have ht' : (1:ℤ)<t := by omega
  rw [Nat.cast_pow] at hN
  obtain ⟨a,b,e,f,ha,hab,he,hc',h1,h2⟩ := sector_param ht' hodd hg hN
  have tb : (t:ℤ) ≤ 8192 := by omega
  have hi : b < 105 := by
    by_contra! h
    have v := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤105) h 2
    nlinarith only [v,he,tb,sq_nonneg (2*a-b)]
  have hv := grid_mem ha hab (by rwa [he]) (by rwa [he]) (by rwa [he])
    (e:=e) (f:=f) (by omega) hr hs hn hg h1 h2
  exact cert b.toNat (by omega) (by omega) hv hr hx hxy hmin hmax hf

end Thue366
#print axioms Thue366.reduce
