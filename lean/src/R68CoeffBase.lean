import A64Map
import A64Peel
import A64Ann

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

/-- Ring homomorphisms into a ring of bounded p-power characteristic
are determined by all Teichmüller digits, without any continuity hypothesis. -/
theorem digit_ext (q : Nat.Primes) {S : Type} [CommRing S] (n : ℕ)
    (hp : (q.val:S)^n = 0) (f g : (prism q).A →+* S)
    (hb : ∀ z : Tilt q, f (L62.bracket q z) = g (L62.bracket q z)) : f = g := by
  have h (k : ℕ) (a : (prism q).A) : (q.val:S)^k ∣ f a - g a := by
    induction k generalizing a with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      obtain ⟨b,ha⟩ := digit q a
      rw [ha,map_add,map_add,map_mul,map_mul,map_natCast,map_natCast,hb,
        add_sub_add_left_eq_sub,← mul_sub,pow_succ']
      exact mul_dvd_mul_left _ (ih b)
  refine RingHom.ext fun a => sub_eq_zero.mp ?_
  simpa only [hp,zero_dvd_iff] using h n a

theorem sharp_change (q : Nat.Primes) (m d : ℕ) (z : Tilt q) :
    sharp q (m+d) z ^ (q.val^d) = sharp q m z := by
  let e := iterateFrobeniusEquiv (Tilt q) q m
  let e' := iterateFrobeniusEquiv (Tilt q) q (m+d)
  let y := e'.symm z
  have hy : y^(q.val^d) = e.symm z := by
    apply e.injective
    rw [e.apply_symm_apply]
    change (y ^ (q.val^d))^(q.val^m) = z
    rw [← pow_mul,← pow_add,Nat.add_comm d m]
    exact e'.apply_symm_apply z
  exact congrArg Subtype.val ((map_pow PreTilt.untilt y _).symm.trans
    (congrArg PreTilt.untilt hy))

variable {n n' : ℕ} (m d : ℕ) (h : n ≤ n')
variable (r : ∀ i, T Z n' i →+* T Z n i)
variable (hr : ∀ i x (k : Fin n), (r i x).slot k = (x.slot (Fin.castLE h k))^(v.resPrime.val^d))
include hr

theorem coeff_compat (a : Tilt v.resPrime) :
    ∀ᶠ i in Z.U, r i (coeff Z n' (m+d) a i) = coeff Z n m a i := by
  filter_upwards [Z.sec_pow (sharp_norm v.resPrime (m+d) a) (p^d)] with i hi
  rw [sharp_change] at hi
  apply W.ext
  intro k
  rw [hr,coeff,Columns.bracket,coeff,Columns.bracket,W.slot_teich,W.slot_teich]
  simp only [Fin.val_castLE]
  by_cases h0 : k.val = 0
  · rw [hi,map_pow]; simp [h0]
  · simp only [h0,↓reduceIte]
    exact zero_pow (pow_ne_zero d v.resPrime.prop.ne_zero)

theorem ordinary_change :
    (GermRing.map r).comp (ordinary Z n' (m+d)) = ordinary Z n m := by
  apply digit_ext v.resPrime n
  · rw [← Nat.cast_pow]
    exact GermRing.cast_zero (t_cast Z n)
  intro a
  rw [RingHom.comp_apply,on_bracket,on_bracket,GermRing.map_mk,GermRing.eq]
  exact coeff_compat Z m d h r hr a

theorem ordinary_compat (a : (prism v.resPrime).A) :
    ∀ᶠ i in Z.U, r i ((chooseRep (ordinary Z n' (m+d))).rep a i) =
      (chooseRep (ordinary Z n m)).rep a i := by
  apply GermRing.eq.mp
  rw [← GermRing.map_mk,represents,represents]
  exact DFunLike.congr_fun (ordinary_change Z m d h r hr) a

end
end Erdos366.Rho
