import R68CoeffBase

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open Erdos366.Action Erdos366.Columns NumberField
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
local notation "p" => v.resPrime.val
open Global366.Jet.L63

theorem powered_bracket (q : Nat.Primes) (d : ℕ) (a : Tilt q) :
    (prism q).frob d (L62.bracket q a) = L62.bracket q (a^(q.val^d)) := by
  rw [(prism q).frob_teich d (bracket_mem q a)]
  have hm := (prism q).T.pow_mem (bracket_mem q a) (q.val^d)
  have h := bracket_reduction q _ hm
  rw [map_pow,reduction_bracket] at h
  exact h.symm

theorem powered_sharp (q : Nat.Primes) (m d : ℕ) (a : Tilt q) :
    sharp q (m+d) (a^(q.val^d)) = sharp q m a := by
  rw [← sharp_change q m d a]
  unfold sharp
  rw [map_pow]
  exact congrArg Subtype.val (map_pow PreTilt.untilt _ _)

/-- A positive frame shift cancels exactly against Witt Frobenius.
Both maps take values in the same ring of germs. -/
theorem ordinary_frob (n m d : ℕ) (a : (prism v.resPrime).A) :
    ordinary Z n (m+d) ((prism v.resPrime).frob d a) = ordinary Z n m a := by
  have eq : (ordinary Z n (m+d)).comp ((prism v.resPrime).frob d).toRingHom =
      ordinary Z n m := by
    apply digit_ext v.resPrime n
    · rw [← Nat.cast_pow]
      exact GermRing.cast_zero (t_cast Z n)
    intro x
    change ordinary Z n (m+d) ((prism v.resPrime).frob d (L62.bracket _ x)) = _
    rw [powered_bracket,on_bracket,on_bracket,coeff,coeff,powered_sharp]
  exact DFunLike.congr_fun eq a

theorem ordinary_signed (n m m' : ℕ) (s : ℤ) (hs : (m':ℤ) = (m:ℤ) + s)
    (a : (prism v.resPrime).A) :
    ordinary Z n m' (signedFrob (prism v.resPrime) s a) = ordinary Z n m a := by
  unfold signedFrob
  split
  · rw [show m' = m + s.toNat by omega,ordinary_frob]
  · rw [show m = m' + (-s).toNat by omega]
    have h := ordinary_frob Z n m' (-s).toNat
      (((prism v.resPrime).frob (-s).toNat).symm a)
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm

theorem ordinary_transport (n m m' : ℕ) (s : ℤ) (hs : (m':ℤ) = (m:ℤ) + s)
    (a : (prism v.resPrime).A) :
    ordinary Z n m' (((prism v.resPrime).frob 0).symm
      (signedFrob (prism v.resPrime) s a)) = ordinary Z n m a := by
  rw [← ordinary_frob Z n m' 0,RingEquiv.apply_symm_apply,Nat.add_zero]
  exact ordinary_signed Z n m m' s hs a

end
end Erdos366.Rho
