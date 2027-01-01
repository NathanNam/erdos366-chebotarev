import CostOrbitRows

/-! Exact determinant sums at each individual prime. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ}

theorem cost_parts (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (p : Nat.Primes) :
    partAt 1 (1-u) (Z-Z^2*u) p =
      3*heightAt (1-u) (Z-Z^2*u) p +
      ((a.factorization p.val:ℝ) + (if p.val=2 then 6 else 0))/8 * log p.val ∧
    partAt 3 (1-u) (Z-Z^2*u) p =
      3*heightAt (1-u) (Z-Z^2*u) p +
      ((a.factorization p.val:ℝ) + (if p.val=2 then 6 else 0))/8 * log p.val +
      (if p.val=3 then 3/2 else 0)*log p.val := by
  constructor
  · have he : shortLines.filter (fun r => lineForm r = 1) = {(0,1),(1,0),(1,-1)} := by
      decide +kernel
    have h : placeMean p (u^3-1) =
        -(((a.factorization p.val:ℝ) + (if p.val=2 then 6 else 0))/8 * log p.val) := by
      simpa [sub_eq_add_neg] using placeMean_shift ha hu (t:=-1) (Or.inr rfl) p
    rw [cost_short_triple hn p he (by decide +kernel) (by decide +kernel),det_one_product hz,
      placeMean_neg,h,sub_neg_eq_add]
  · have he : shortLines.filter (fun r => lineForm r = 3) = {(1,-2),(1,1),(2,-1)} := by
      decide +kernel
    have h : placeMean p (u^3+1) =
        -(((a.factorization p.val:ℝ) + (if p.val=2 then 6 else 0))/8 * log p.val) := by
      simpa using placeMean_shift ha hu (t:=1) (Or.inl rfl) p
    have ne : (2*Z+1)^3*(u^3+1) ≠ 0 := by
      rw [← det_three_product hz]
      exact mul_ne_zero (mul_ne_zero (detValue_ne hn (by decide +kernel))
        (detValue_ne hn (by decide +kernel))) (detValue_ne hn (by decide +kernel))
    rw [cost_short_triple hn p he (by decide +kernel) (by decide +kernel),det_three_product hz,
      placeMean_mul p (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),h,
      placeMean_discriminant hz]
    ring

variable {p : Nat.Primes}

theorem cost_good_height {A : ℤ} (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0)
    (hp : p.val ≠ 3) : heightAt (1-u) (Z-Z^2*u) p = 0 := by
  have hsq : (Z-Z^2)^2 = -3 := by linear_combination (Z^2-3*Z+3)*hz
  have h0 : Z-Z^2 ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  have ht (p : Nat.Primes) (q : PPlace E p.val) :
      log (q.val.abv (Z-Z^2)) ≤ logSize p q (1-u) (Z-Z^2*u) := by
    let τ := atPlace p q
    have hn : ‖τ Z‖=1 := by
      have h := Fontaine93.zetaUnit (p:=p)
        (show (τ Z)^2+τ Z+1=0 by simpa using congrArg τ hz)
      simpa only [VExact,neg_zero,rpow_zero] using h
    apply log_le_log (q.val.abv.pos h0)
    simp only [← norm_atPlace]
    rw [show Z-Z^2 = (Z-Z^2*u) - Z^2*(1-u) by ring,map_sub (atPlace p q) (Z-Z^2*u)]
    rw [sub_eq_add_neg]
    apply le_trans (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_neg,map_mul,norm_mul,map_pow,norm_pow,show ‖atPlace p q Z‖ = 1 from hn,one_pow,one_mul,
      max_comm]
  apply le_antisymm (cover_finite hz hu p)
  apply sum_nonneg
  intro q _
  refine mul_nonneg (Place.weight_pos _).le ((le_of_eq ?_).trans (ht p q))
  have hh : ‖atPlace p q (Z-Z^2)‖^2 = ‖(3:ℂ_[p])‖ := by
    rw [← norm_pow,← map_pow,hsq,map_neg,norm_neg,map_ofNat]
  have hl := congrArg log hh
  have h3 : log ‖(3:ℂ_[p])‖ = 0 := by simpa [hp] using cost_log_prime p Nat.prime_three
  rw [log_pow,h3,norm_atPlace] at hl
  push_cast at hl
  linarith only [hl]

theorem cost_orbit (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (hp : 5 ≤ p.val) :
    partAt 1 (1-u) (Z-Z^2*u) p = (a.factorization p.val:ℝ)/8 * log p.val ∧
    partAt 3 (1-u) (Z-Z^2*u) p = (a.factorization p.val:ℝ)/8 * log p.val := by
  have h3 : p.val ≠ 3 := by omega
  have h2 : p.val ≠ 2 := by omega
  simpa [cost_good_height hz hu h3,h2,h3] using cost_parts ha hz hu hn p

theorem cost_two (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (hp : p.val=2) :
    partAt 1 (1-u) (Z-Z^2*u) p = ((a.factorization 2:ℝ)+6)/8 * log 2 ∧
    partAt 3 (1-u) (Z-Z^2*u) p = ((a.factorization 2:ℝ)+6)/8 * log 2 := by
  have h3 : p.val ≠ 3 := by omega
  simpa [cost_good_height hz hu h3,hp] using cost_parts ha hz hu hn p

end
end Global366
#print axioms Global366.cost_parts
#print axioms Global366.cost_good_height
#print axioms Global366.cost_orbit
#print axioms Global366.cost_two
