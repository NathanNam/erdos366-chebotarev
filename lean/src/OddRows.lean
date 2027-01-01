import OddInterval

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

theorem sector {x y : ℤ} (hx : 0≤x) (hy : 0≤y) (hxy : x≤y)
    (hf : |form x y|=1) (hsmall : normE x y ≤ 2^102) :
    normE x y=1 ∨ normE x y=7 := by
  have huv : y≤2^52 := by
    unfold normE at hsmall
    by_contra! h
    have e := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2^52) h.le 2
    nlinarith only [e,hsmall,sq_nonneg (2*x-y)]
  by_cases h : y≤6
  · interval_cases y <;> interval_cases x <;> norm_num [form,normE] at *
  have hy' : 0<y := by omega
  exfalso
  by_cases z0 : y≤15
  · exact forbid hx hy' hxy hf 7 15 8 23 (by omega) (by omega) (by decide +kernel)
  by_cases z1 : y≤35
  · exact forbid hx hy' hxy hf 16 35 25 72 (by omega) (by omega) (by decide +kernel)
  by_cases z2 : y≤233
  · exact forbid hx hy' hxy hf 36 233 199 573 (by omega) (by omega) (by decide +kernel)
  by_cases z3 : y≤8617
  · exact forbid hx hy' hxy hf 234 8617 2993 8618 (by omega) (by omega) (by decide +kernel)
  by_cases z4 : y≤12945931
  · exact forbid hx hy' hxy hf 8618 12945931 4496075 12945932 (by omega) (by omega) (by decide +kernel)
  by_cases z5 : y≤12838504803393
  · exact forbid hx hy' hxy hf 12945932 12838504803393 4458765926155 12838504803394 (by omega) (by omega) (by decide +kernel)
  exact forbid hx hy' hxy hf 12838504803394 (2^52) 159267651304441112651 458592924625814051154 (by omega) (by omega) (by decide +kernel)

end Odd366
#print axioms Odd366.sector
