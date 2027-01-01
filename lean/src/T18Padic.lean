import T18Witt
import R18Signed
import Mathlib.RingTheory.WittVector.Compare

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.NumberTheory.Beal.Jets Global366 Global366.Jet.L62

/-- The standard copy of the p-adic integers in the chosen Witt ring,
via the map of Witt rings from the prime field to the tilt. -/
def padic (p : Nat.Primes) : ℤ_[p.val] →+* (prism p).A :=
  (WittVector.map (ZMod.castHom (dvd_refl p.val) (Tilt p))).comp
    (WittVector.equiv p.val).symm.toRingHom

theorem padic_injective (p : Nat.Primes) : Function.Injective (padic p) :=
  (WittVector.map_injective (p := p.val) _ (ZMod.castHom_injective (Tilt p))).comp
    (WittVector.equiv p.val).symm.injective

/-- Divisibility by all powers of p kills every Witt coordinate. -/
theorem padic_separated (p : Nat.Primes) (x : (prism p).A)
    (h : ∀ n : ℕ, (p.val : (prism p).A)^n ∣ x) : x = 0 := by
  apply WittVector.ext (p := p.val) (R := Tilt p)
  intro i
  obtain ⟨y,hy⟩ := h (i+1)
  rw [hy,mul_comm]
  exact (WittVector.mul_pow_charP_coeff_zero (y : WittVector p.val (Tilt p))
    (Nat.lt_succ_self i)).trans (WittVector.zero_coeff p.val (Tilt p) i).symm

/-- No continuity of either homomorphism is required. -/
theorem padic_unique (p : Nat.Primes) (f g : ℤ_[p.val] →+* (prism p).A) : f = g := by
  apply RingHom.ext
  intro x
  apply sub_eq_zero.mp
  apply padic_separated p
  intro n
  let k := (PadicInt.toZModPow n x).val
  have ha : (p.val : ℤ_[p.val])^n ∣ x - k := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub,map_natCast,sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  have hd (u : ℤ_[p.val] →+* (prism p).A) :
      (p.val : (prism p).A)^n ∣ u x - k := by
    simpa only [map_sub,map_pow,map_natCast] using map_dvd u ha
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (hd f) (hd g)

theorem frob_padic (p : Nat.Primes) (f : ℤ_[p.val] →+* (prism p).A) (x : ℤ_[p.val]) :
    (prism p).frob 1 (f x) = f x :=
  DFunLike.congr_fun (padic_unique p (((prism p).frob 1).toRingHom.comp f) f) x

end
end Erdos366.Transport
