import FullWindow
import Mathlib.Algebra.QuadraticAlgebra.Basic
namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "EZ" => QuadraticAlgebra ℤ (-1) (-1)
open Finset
open scoped QuadraticAlgebra

/-- The integer coefficient of 1 in the basis (1,t+ω). -/
def slot (t : ℤ) : EZ →+ ℤ where
  toFun z := z.re - t*z.im
  map_zero' := by simp
  map_add' z w := by simp; ring

@[simp] lemma slot_value (t : ℤ) (z : EZ) : slot t z = z.re - t*z.im := rfl

theorem slot_mul (t a : ℤ) (z : EZ) : slot t (a*z) = a * slot t z := by
  simp; ring

theorem slot_shape {t : ℤ} (ht : t=1 ∨ t=2) (k : ℤ) :
    (1-(⟨t,1⟩ : EZ)) * star (⟨1+k*t,k⟩ : EZ) =
      (⟨1+(-k-1)*t,-k-1⟩ : EZ) := by
  rcases ht with rfl|rfl <;> ext <;> simp <;> ring

theorem slot_powers {t : ℤ} {p m d : ℕ} (h : p=6*m+d) (R : EZ) (l : ℤ)
    (hr : R^6=(l:EZ)) (hs : slot t (R^d)=0)
    (hn : (1-R)^6=1) (hw : (1-R)^d=1-(⟨t,1⟩ : EZ)) :
    slot t (R^p)=0 ∧ (1-R)^p=1-(⟨t,1⟩ : EZ) := by
  rw [h,pow_add,pow_mul,hr,← Int.cast_pow,slot_mul,hs,mul_zero,pow_add,pow_mul,hn,
    one_pow,one_mul,hw]
  exact ⟨rfl,rfl⟩

theorem residue_six {p : ℕ} (hp : Nat.Prime p) (h5 : 5≤p) :
    p=6*(p/6)+1 ∨ p=6*(p/6)+5 := by
  have ho := hp.eq_two_or_odd
  have ht : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  omega

/-- Both choices of generator give a basis; the exponent selects the orientation. -/
theorem slot_choose {p : ℕ} (hp : Nat.Prime p) (h5 : 5≤p)
    {t : ℤ} (ht : t=1 ∨ t=2) :
    ∃ R : EZ, ((R.im=1 ∨ R.im= -1) ∧ (1-R)*star R = -R) ∧
      (Odd (slot t R) ∨ (slot t R=0 ∧ Odd (slot t (R^2)))) ∧
      slot t (R^p)=0 ∧ (1-R)^p=1-(⟨t,1⟩ : EZ) := by
  rcases ht with rfl|rfl <;> rcases residue_six hp h5 with h|h
  · refine ⟨⟨1,1⟩,by decide,by decide,slot_powers h _ 1 ?_ ?_ ?_ ?_⟩ <;> decide
  · refine ⟨⟨0,-1⟩,by decide,by decide,slot_powers h _ 1 ?_ ?_ ?_ ?_⟩ <;> decide
  · refine ⟨⟨2,1⟩,by decide,by decide,slot_powers h _ (-27) ?_ ?_ ?_ ?_⟩ <;> decide
  · refine ⟨⟨1,-1⟩,by decide,by decide,slot_powers h _ (-27) ?_ ?_ ?_ ?_⟩ <;> decide

end Odd366
#print axioms Odd366.slot_shape
#print axioms Odd366.slot_choose
