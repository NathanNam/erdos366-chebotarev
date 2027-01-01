import CostOrbitThree

/-! Explicit finite contribution to the height, with the sharpened lower
bound coming from the triangle inequality at the infinite places. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ}

theorem cost_projective (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (hm : a.factorization 3=0 ∨ 3≤a.factorization 3) :
    projective (1-u) (Z-Z^2*u) = archMean (1-u) (Z-Z^2*u) +
      (if a.factorization 3=0 then 0 else -log 3 / 16) := by
  let p : Nat.Primes := ⟨3,Nat.prime_three⟩
  have he (q : Nat.Primes) (hq : q≠p) : heightAt (1-u) (Z-Z^2*u) q = 0 :=
    cost_good_height hz hu (fun h => hq (Subtype.ext h))
  rw [projective,tsum_eq_single p he,cost_three_height ha hz hu hn (p:=p) rfl hm]

theorem cost_projective_lower (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (hm : a.factorization 3=0 ∨ 3≤a.factorization 3) :
    log a / 24 + log 2 / 4 + 3 * log 3/16 ≤ projective (1-u) (Z-Z^2*u) := by
  have h := triangle_lower ha hz hu hn
  unfold triangleLoss at h
  rw [cost_projective ha hz hu hn hm]
  split <;> linarith only [h,log_nonneg (by norm_num : (1:ℝ) ≤ 3)]

end
end Global366
#print axioms Global366.cost_projective
#print axioms Global366.cost_projective_lower
