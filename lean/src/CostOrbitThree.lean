import CostOrbitLocal

/-! In the cube-full range the local projective height is explicit at 3.
The norm of U³−1 accounts for the total weight of the close branch. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ} {p : Nat.Primes}

theorem cost_three_height_pos (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hp : p.val=3)
    (hm : 3≤a.factorization 3) :
    heightAt (1-u) (Z-Z^2*u) p = -log 3 / 16 := by
  let m := (a.factorization 3:ℝ)
  have h3 : 3 ≤ m := by unfold m; exact_mod_cast hm
  have hA : VExact p.val (-(a:ℂ_[p])) m := by
    simpa only [hp] using (valNat p (show 0 < a by omega)).neg
  have hs : 2*m*heightAt (1-u) (Z-Z^2*u) p = placeMean p (u^3-1) := by
    unfold heightAt placeMean
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    let τ := atPlace p v
    have hu' : FullPoly (-(a:ℂ_[p])) (τ u) = 0 := by
      simpa [FullPoly,map_ofNat] using congrArg τ hu
    have hz' : (τ Z)^2+τ Z+1=0 := by simpa using congrArg τ hz
    have hb : VBound p.val (τ u) 0 := by
      rw [VBound,neg_zero,Real.rpow_zero,norm_atPlace]
      exact (FinPlace.isIntegral_iff _).mp (cover_integral hu) v.val
    have h := cost_three_local hp h3 hA hz' hu' hb
    rw [mul_left_comm]
    exact congrArg (v.place.weight * ·) (by
      simpa only [logSize,← norm_atPlace,map_sub,map_one,map_pow,map_mul] using h)
  have hh : placeMean p (u^3-1) = -(m/8 * log 3) := by
    simpa [m,hp,sub_eq_add_neg] using placeMean_shift ha hu (t:=-1) (Or.inr rfl) p
  apply mul_left_cancel₀ (show 2*m ≠ 0 by linarith only [h3])
  rw [hs,hh]
  ring

theorem cost_three_height (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (hp : p.val=3) (hm : a.factorization 3=0 ∨ 3≤a.factorization 3) :
    heightAt (1-u) (Z-Z^2*u) p = if a.factorization 3=0 then 0 else -log 3 / 16 := by
  rcases hm with h|h
  · rw [ite_eq_left h]
    apply le_antisymm (cover_finite hz hu p)
    have h0 : 0 ≤ partAt 1 (1-u) (Z-Z^2*u) p :=
      sum_nonneg (fun f _ => detAt_nonneg hn f p)
    rw [(cost_parts ha hz hu hn p).1] at h0
    norm_num [hp,h] at h0
    linarith only [h0]
  · rw [ite_eq_right (by omega)]
    exact cost_three_height_pos ha hz hu hp h

theorem cost_three (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (hp : p.val=3) (hm : a.factorization 3=0 ∨ 3≤a.factorization 3) :
    let c := if a.factorization 3=0 then (0:ℝ) else 3/16
    partAt 1 (1-u) (Z-Z^2*u) p = ((a.factorization 3:ℝ)/8-c) * log 3 ∧
    partAt 3 (1-u) (Z-Z^2*u) p = ((a.factorization 3:ℝ)/8-c+3/2) * log 3 := by
  dsimp only
  obtain ⟨h₁,h₃⟩ := cost_parts ha hz hu hn p
  rw [h₁,h₃,cost_three_height ha hz hu hn hp hm]
  norm_num [hp]
  split <;> constructor <;> ring

end
end Global366
#print axioms Global366.cost_three_height_pos
#print axioms Global366.cost_three_height
#print axioms Global366.cost_three
