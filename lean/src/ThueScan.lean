import ThueFloor

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000
open Global366.SlotEnergy.Component

def NoncubeScan : Prop :=
  ∀ x y z : ℕ, 0<x → 0<y → 0<z → Squarefree (y*z) → 1<y*z →
    (∀ u : ℕ, x^3*y^4*z^5 ≠ u^3) →
    6*(x^6*y^11*z^16) ≤ 7*2^192 → ¬ Nat.Full 2 (x^3*y^4*z^5-1)

theorem cube_part {a u : ℕ} (ha : 1<a) (he : a=u^3) (hw : 6*a^2 ≤ 7*2^192) :
    ¬ Nat.Full 2 (a-1) := by
  intro hf
  have h := (cube_floor (by omega : 0<a-1) hf
    ((Nat.sub_add_cancel ha.le).trans he)).2
  have hl : 2^102 ≤ a := by omega
  have lb := Nat.pow_le_pow_left hl 2
  omega

theorem recover (rest : NoncubeScan) : ShortScan := by
  intro x y z hx hy hz hs ha hw
  have no (u : ℕ) (he : x^3*y^4*z^5=u^3) : ¬Nat.Full 2 (x^3*y^4*z^5-1) := by
    apply cube_part ha he
    apply le_trans _ hw
    apply Nat.mul_le_mul_left
    rw [show x^6*y^11*z^16=(x^3*y^4*z^5)^2*(y^3*z^6) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  by_cases h : ∃ u : ℕ, x^3*y^4*z^5=u^3
  · obtain ⟨u,he⟩ := h
    exact no u he
  push Not at h
  have hl : 1<y*z := by
    by_contra! bad
    have hy' := Nat.le_mul_of_pos_right y hz
    have hz' := Nat.le_mul_of_pos_left z hy
    apply h x
    simp [show y=1 by omega,show z=1 by omega]
  exact rest x y z hx hy hz hs hl h hw

theorem scan_iff : ShortScan ↔ NoncubeScan := by
  refine ⟨fun scan x y z hx hy hz hs _ he hw => scan x y z hx hy hz hs ?_ hw, recover⟩
  have h := he 1
  have : 0<x^3*y^4*z^5 := by positivity
  rw [one_pow] at h
  omega

end Thue366
#print axioms Thue366.cube_part
#print axioms Thue366.recover
#print axioms Thue366.scan_iff
