import SK183ScalarRun

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/-- The sum of absolute values before extracting a single coefficient
bounds every entry. No restriction on the phase of either row is needed. -/
theorem rowNorm199 (n i l : ℕ) (a b c d : ℂ) :
    ‖SymStep.entry n i l a b c d‖ ≤ (‖a‖ + ‖b‖)^i * (‖c‖ + ‖d‖)^(n-i) := by
  rw [SymStep.entry,add_pow,add_pow,Finset.sum_mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split
  · simp only [norm_mul,norm_pow,Complex.norm_natCast,le_refl]
  · rw [norm_zero]
    positivity

/-- The degree n substitution incurs a uniform log cost n log 2 at
infinity. The initial row bound may itself be smaller than one. -/
theorem entryArch199 (i l : Fin (n+1)) {a b c d : ℂ} {R : ℝ}
    (ha : ‖a‖ ≤ Real.exp R) (hb : ‖b‖ ≤ Real.exp R)
    (hc : ‖c‖ ≤ Real.exp R) (hd : ‖d‖ ≤ Real.exp R) :
    ‖SymStep.entry n i.val l.val a b c d‖ ≤ Real.exp ((n:ℝ)*(R+Real.log 2)) := by
  rw [Real.exp_nat_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2),mul_two]
  refine (rowNorm199 n i.val l.val a b c d).trans ?_
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ ‖a‖+‖b‖) (add_le_add ha hb) i.val
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ ‖c‖+‖d‖) (add_le_add hc hd) (n-i.val)
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
    (by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)])

omit [IsGalois ℚ E] in
/-- The scalar cost is incurred once, after the symmetric-power lift. -/
theorem scalarArch199 (τ : E →ₐ[ℚ] ℂ) (i l : Fin (n+1))
    {z a b c d : E} {Z R : ℝ} (hz : ‖τ z‖ ≤ Real.exp Z)
    (ha : ‖τ a‖ ≤ Real.exp R) (hb : ‖τ b‖ ≤ Real.exp R)
    (hc : ‖τ c‖ ≤ Real.exp R) (hd : ‖τ d‖ ≤ Real.exp R) :
    ‖τ (z * SymStep.entry n i.val l.val a b c d)‖ ≤
      Real.exp (Z + (n:ℝ)*(R+Real.log 2)) := by
  rw [map_mul,norm_mul,Real.exp_add]
  have h := SymStep.entry_map τ.toRingHom n i.val l.val a b c d
  change τ (SymStep.entry n i.val l.val a b c d) =
    SymStep.entry n i.val l.val (τ a) (τ b) (τ c) (τ d) at h
  rw [h]
  exact mul_le_mul hz (entryArch199 i l ha hb hc hd) (norm_nonneg _) (Real.exp_pos _).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rowNorm199
#print axioms Erdos366.Skeleton.Neutral.entryArch199
#print axioms Erdos366.Skeleton.Neutral.scalarArch199
