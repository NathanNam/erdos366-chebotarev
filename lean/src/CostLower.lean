import CostLocal
import CostTangent

/-! Lower estimates for all fitted tests, including unrounded weights. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
open Real
variable {Z u x y : E} {a m : ℕ} {T : Family E} {r₁ r₃ : ℝ}


theorem balance_lower (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hm : 3 ≤ a.factorization p.val)
    (he : p.val ∉ sevenA) (hd : ¬p.val ∣ a.factorization p.val) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, Fits (T p v) (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) :
    (0.737 / (8*a.factorization p.val))*log p.val ≤ localBalance (1-u) (Z-Z^2*u) T p := by
  have hc : (3:ℝ) ≤ a.factorization p.val := by exact_mod_cast hm
  have hpos : (0:ℝ) < a.factorization p.val := by linarith
  rw [show (0.737:ℝ)/(8*a.factorization p.val) =
    (0.438/a.factorization p.val+0.299/a.factorization p.val)/8 by field_simp; ring]
  refine balance_bound ha hp hm he hz hu hn ht ?_ ?_ ?_
  · exact (div_le_iff₀ hpos).mpr (by nlinarith [sq_nonneg ((a.factorization p.val:ℝ)-3)])
  · exact (div_le_iff₀ hpos).mpr (by nlinarith [sq_nonneg ((a.factorization p.val:ℝ)-3)])
  intro t hf h hw ht'
  simpa only [ite_div] using cost_net hp hf hc h.1 (h.exact hd) hw ht'

theorem balance_order_three (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hm : a.factorization p.val=3)
    (he : p.val ∉ sevenA) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, Fits (T p v) (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) :
    0.03128425*log p.val ≤ localBalance (1-u) (Z-Z^2*u) T p := by
  rw [show (0.03128425:ℝ)=(0.150469+0.099805)/8 by norm_num]
  refine balance_bound ha hp hm.ge he hz hu hn ht (by norm_num [hm]) (by norm_num [hm]) ?_
  intro t hf h hw ht'
  have hd : ¬p.val ∣ a.factorization p.val := fun he =>
    (by omega : a.factorization p.val < p.val).not_ge (Nat.le_of_dvd (by omega) he)
  have hj := h.exact hd
  have hc := h.1
  rw [hm,Nat.cast_ofNat] at hc hj ⊢
  rw [show (3:ℝ)-1=2 by norm_num] at hj
  exact cost_net_three hp hf hc hj hw ht'

end Cost
end
end Global366

#print axioms Global366.Cost.balance_lower
#print axioms Global366.Cost.balance_order_three
