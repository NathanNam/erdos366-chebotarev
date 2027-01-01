import SK200Theta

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


open Chebyshev
open ArithmeticFunction hiding log id

def theta315 (q r : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc 0 ⌊t⌋₊ with p.Prime ∧ p ≡ r [MOD q], Real.log p

theorem compare315 (q r : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊t⌋₊ with n ≡ r [MOD q], Λ n) - theta315 q r t ∈
      Set.Icc 0 (ψ t - θ t) := by
  let I := Finset.Icc 0 ⌊t⌋₊
  let R := I.filter (fun n => n ≡ r [MOD q])
  have hθ : theta315 q r t = ∑ p ∈ R with p.Prime, Real.log p := by
    simp only [R,I,theta315,Finset.filter_filter,and_comm]
  rw [hθ,theta_eq_sum_Icc,psi_eq_sum_Icc,Finset.sum_filter (s := R),
      Finset.sum_filter (s := I) (p := Nat.Prime),← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
  have h (n : ℕ) : 0 ≤ Λ n - (if n.Prime then Real.log n else 0) := by
    split
    · rename_i hn
      rw [vonMangoldt_apply_prime hn,sub_self]
    · rw [sub_zero]
      exact vonMangoldt_nonneg
  exact ⟨Finset.sum_nonneg (fun i _ => h i),
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => h i)⟩

theorem limit315 {q r : ℕ} [NeZero q] (hr : r.Coprime q) :
    Tendsto (fun t : ℝ => theta315 q r t / t) atTop (𝓝 (Nat.totient q : ℝ)⁻¹) := by
  have h := ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop hr
  have hh := h.sub (tendsto_psi_div_atTop.sub thetaPnt200)
  rw [sub_self,sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh h
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_comm.mp (compare315 q r t).2) ht.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_le_div_of_nonneg_right (sub_nonneg.mp (compare315 q r t).1) ht.le

theorem scale315 {q r : ℕ} [NeZero q] (hr : r.Coprime q)
    {ρ c : ℝ} (hρ : 1 < ρ) (hc : 0 < c) :
    Tendsto (fun j : ℕ => theta315 q r (c * ρ^j) / ρ^j) atTop
      (𝓝 ((Nat.totient q : ℝ)⁻¹ * c)) := by
  have h := ((limit315 hr).comp
    ((tendsto_pow_atTop_atTop_of_one_lt hρ).const_mul_atTop hc)).mul_const c
  refine h.congr fun j => ?_
  change theta315 q r (c * ρ^j) / (c * ρ^j) * c = theta315 q r (c * ρ^j) / ρ^j
  rw [mul_comm c (ρ^j), ← div_div, div_mul_cancel₀ _ hc.ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.theta315
#print axioms Erdos366.Skeleton.Neutral.compare315
#print axioms Erdos366.Skeleton.Neutral.limit315
#print axioms Erdos366.Skeleton.Neutral.scale315
