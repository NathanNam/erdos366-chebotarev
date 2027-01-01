import SK1163Target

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000
variable {B A : Type} [Field B] [CharZero B] [Field A] [CharZero A] [IsAlgClosed A]
    {p : Nat.Primes} (L : LocalModel B p) (I : Sector) (σ : A →+* B)
    (P₀ : Finset Nat.Primes)

/-- The two probabilities are exactly 1/m and 1-1/m. -/
def costBit1163 (m : ℕ) (b : Bool) : ℝ :=
  -log (if b then 1 / (m : ℝ) else 1 - 1 / (m : ℝ))

def indicator1163 {m : ℕ} [NeZero m] (x : Fin m) : Bool := decide (x = 0)

theorem budget1163 {m : ℕ} (hm : 1 < m) (a : Finset Bool) :
    ∑ b ∈ a, exp (-costBit1163 m b) ≤ 1 := by
  have h : 1 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : 0 < 1 / (m:ℝ) := by positivity
  have h₂ : 0 < 1 - 1 / (m:ℝ) := sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < m)).mpr h)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ a)
    (fun _ _ _ => (exp_pos _).le)).trans ?_
  rw [Fintype.sum_bool]
  change exp (- -log (1 / (m:ℝ))) + exp (- -log (1 - 1 / (m:ℝ))) ≤ 1
  rw [neg_neg, neg_neg,exp_log h₁,exp_log h₂]
  linarith

theorem average1163 {m : ℕ} [NeZero m] (hm : 1 < m) :
    (∑' z : Fin m, costBit1163 m (indicator1163 z)) / (m:ℝ) = entropy1163 (1 / m) := by
  have h : 1 < (m:ℝ) := by exact_mod_cast hm
  have h₀ : (m:ℝ) ≠ 0 := by positivity
  rw [tsum_fintype, ← add_sum_erase _ _ (mem_univ 0)]
  rw [sum_congr (g := fun _ => -log (1 - 1/(m:ℝ))) rfl
    (fun i hi => by simp [costBit1163, indicator1163, (mem_erase.mp hi).1]),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hm.le,Nat.cast_one]
  change (-log (1/(m:ℝ)) + ((m:ℝ)-1) * -log (1 - 1/(m:ℝ))) / m = _
  unfold entropy1163
  field_simp
  ring

/-- Prices 8004–8011. The sector mass is retained. -/
theorem bitCost1163 {m : ℕ} [NeZero m] (hm : 1 < m) {h : ℝ} (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => indicator1163) : LocalModel.BoseImpl.Test L.series I
      (fun _ => Fin m)).Bound ⊥ (Asymptotic.const (LocalModel.U B)
        (h * I.mass * entropy1163 (1/m))) := by
  have hb := Read.tap_bound (L := L.series) (I := I)
    (f := fun _ => indicator1163 (m := m)) (up h) 0 etype
    (fun _ => costBit1163 m) (.of_forall fun _ a _ => budget1163 hm a)
  simp only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left hh,Sector.width_const,
    Nat.card_fin,average1163 hm,Asymptotic.mk_const] at hb
  rwa [mul_comm h I.mass]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.costBit1163
#print axioms Erdos366.Skeleton.Neutral.indicator1163
#print axioms Erdos366.Skeleton.Neutral.budget1163
#print axioms Erdos366.Skeleton.Neutral.average1163
#print axioms Erdos366.Skeleton.Neutral.bitCost1163
