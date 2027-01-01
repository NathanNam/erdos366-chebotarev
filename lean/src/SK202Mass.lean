import SK202Fibres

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


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  {m : ℕ} (R : Sheets201 E S n m) {δ : ℝ} (hδ : 0 < δ)
  (k : Option S × Gal(E/ℚ) → Fin m → ℕ)

open Finset

def damp202 (K : ℝ) (p : Nat.Primes) := K * (Real.log p.val / p.val)

theorem nonneg202 {K : ℝ} (hK : 0 ≤ K) (p : Nat.Primes) : 0 ≤ damp202 K p :=
  mul_nonneg hK (div_nonneg (Real.log_nonneg
    (by exact_mod_cast p.property.one_le)) (Nat.cast_nonneg _))

theorem total202 (ρ K C : ℝ) (hK : 0 ≤ K)
    (hc : ∀ z i, ∑ p ∈ (finiteResonant183 d.mesh (ρ^(k z i)) ρ).toFinset,
      Real.log p.val / p.val ≤ C) :
    ∑ v ∈ extra201 d b a k ρ, v.place.weight * damp202 K v.resPrime ≤
      (Fintype.card (Option S × Gal(E/ℚ)) : ℝ) * (K * C) * m := by
  refine (sum_le_sum_of_subset_of_nonneg (subset202 d b a k ρ)
    (fun v _ _ => mul_nonneg v.place.weight_pos.le (nonneg202 hK _))).trans ?_
  rw [fibreWeight202]
  unfold resSet202
  refine (unionCost202 _ _ (nonneg202 hK) _).trans ?_
  calc
    _ ≤ ∑ _z : Option S × Gal(E/ℚ), ∑ _i : Fin m, K*C := by
      refine sum_le_sum fun z _ => (unionCost202 _ _ (nonneg202 hK) _).trans ?_
      refine sum_le_sum fun i _ => ?_
      unfold damp202
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hc z i) hK
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- First take the weighted sum, then pay for the number of
bands with the same-prime deficit. No bound on the largest band
and no density estimate on the union of bands occurs here. -/
theorem sumLoss202 {ρ K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hc : ∀ z i, ∑ p ∈ (finiteResonant183 d.mesh (ρ^(k z i)) ρ).toFinset,
      Real.log p.val / p.val ≤ C)
    (L : FinPlace E → ℝ) {D ε : ℝ} (he : 0 ≤ ε) (hd : m * D ≤ ε)
    (hl : ∀ v ∈ extra201 d b a k ρ, L v ≤ damp202 K v.resPrime * D) :
    ∑ v ∈ extra201 d b a k ρ, v.place.weight * L v ≤
      (Fintype.card (Option S × Gal(E/ℚ)) : ℝ) * (K*C) * ε := by
  have hm : (m:ℝ) * max D 0 ≤ ε := by
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg m),mul_zero]
    exact max_le hd he
  let A := (Fintype.card (Option S × Gal(E/ℚ)) : ℝ) * (K*C)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (show 0 ≤ A by unfold A; positivity))
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total202 d b a k ρ K C hK hc) (le_max_right D 0))
  rw [sum_mul]
  refine sum_le_sum fun v hv => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hl v hv).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (nonneg202 hK _))) v.place.weight_pos.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.damp202
#print axioms Erdos366.Skeleton.Neutral.nonneg202
#print axioms Erdos366.Skeleton.Neutral.total202
#print axioms Erdos366.Skeleton.Neutral.sumLoss202
