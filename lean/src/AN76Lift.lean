import OAI.NumberTheory.Beal.Cone.Entropy
import Mathlib.Data.ZMod.Basic

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
open Finset

abbrev modulus (r : ℕ) : ℕ := 2*r + 1

/-- Representative of the actual residue in [-r,r]. -/
def center {r : ℕ} (y : ZMod (modulus r)) : ℤ :=
  ((y + r).val : ℤ) - r

variable {r : ℕ}
theorem bounded (y : ZMod (modulus r)) :
    -(r:ℤ) ≤ center y ∧ center y ≤ r := by
  have h := ZMod.val_lt (y + (r : ZMod (modulus r)))
  unfold center
  unfold modulus at h
  omega

theorem residue (y : ZMod (modulus r)) : (center y : ZMod (modulus r)) = y := by
  simp [center]

theorem exact_center (x : ℤ) (h : x.natAbs ≤ r) :
    center (r := r) (x : ZMod (modulus r)) = x := by
  have hv := ZMod.val_intCast (n := modulus r) (x+r)
  rw [Int.cast_add,Int.cast_natCast,Int.emod_eq_of_lt (by omega)
    (by unfold modulus; omega)] at hv
  unfold center
  omega

def carry (x : ℤ) (y : ZMod (modulus r)) : ℤ :=
  x - center y - center (r := r) ((x : ZMod (modulus r)) - y)

/-- Equality of integral lifts, before taking any finite quotient. -/
theorem decompose (x : ℤ) (y : ZMod (modulus r)) :
    x - center y = center (r := r) ((x : ZMod (modulus r)) - y) + carry x y := by
  unfold carry
  omega

theorem cases_of_carry (x : ℤ) (hx : x.natAbs ≤ r) (y : ZMod (modulus r)) :
    carry x y = if (r:ℤ) < x - center y then (modulus r:ℤ)
      else if x - center y < -(r:ℤ) then -(modulus r:ℤ) else 0 := by
  have hy := bounded y
  have key (c : ℤ) (hc : (c : ZMod (modulus r)) = 0) (h : (x - center y - c).natAbs ≤ r) :
      carry x y = c := by
    have hw := exact_center (x - center y - c) h
    rw [Int.cast_sub,Int.cast_sub,hc,sub_zero,residue] at hw
    unfold carry
    omega
  split
  · exact key _ (by simp only [Int.cast_natCast,ZMod.natCast_self]) (by unfold modulus; omega)
  · split
    · exact key _ (by simp only [Int.cast_neg,Int.cast_natCast,ZMod.natCast_self,neg_zero]) (by unfold modulus; omega)
    · exact key _ (by simp) (by omega)

theorem support (x : ℤ) (hx : x.natAbs ≤ r) (y : ZMod (modulus r)) :
    carry x y = 0 ∨ carry x y = modulus r ∨ carry x y = -(modulus r:ℤ) := by
  rw [cases_of_carry x hx y]
  split_ifs <;> simp

end
end Erdos366.Carry
