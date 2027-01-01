import SK1158Fresh
import SK1158Budget
import SK999End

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


open Real Finset
set_option maxHeartbeats 2700000

theorem primeLimit1158 (p : Nat.Primes) :
    Tendsto (fun b : ℕ => log (size995 p b) / b) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun b : ℕ => log b / b) atTop (𝓝 (0:ℝ)) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun b : ℕ => log p.val / b) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₃ := h₂.add (h₁.const_mul 2)
  simp only [mul_zero,add_zero] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h₃ (Eventually.of_forall ?_) ?_
  · intro b
    have hs : 1 < (size995 p b:ℝ) := by exact_mod_cast Seed.one_lt_q p (index995 p b)
    exact div_nonneg (log_nonneg hs.le) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with b hb
  have h : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hs : 1 < (size995 p b:ℝ) := by exact_mod_cast Seed.one_lt_q p (index995 p b)
  have hl := log_le_log (zero_lt_one.trans hs) (bounds995 p b).2.2
  rw [max_eq_right (one_le_pow₀ h),log_mul hp.ne' (by positivity),log_pow] at hl
  refine le_trans (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (b:ℝ))) ?_
  push_cast
  exact le_of_eq (by ring)

theorem letterLimit1158 (P : Finset Nat.Primes) :
    Tendsto (fun b : ℕ => log (Nat.card (letters996 P b)) / b) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (s:=univ)
    (f:=fun (p : P) (b : ℕ) => log (size995 p.val b) / b)
    (fun p _ => primeLimit1158 p.val)
  simp only [sum_const_zero,← sum_div] at h
  simpa only [count999] using h

theorem enlarged1158 (A C S B : Type) [Finite A] [Finite C] [Fintype S] [Finite B]
    [Nonempty A] [Nonempty C] [Nonempty B] :
    log (Nat.card (freshX1158 A B C S))/2 =
    log (Nat.card (A × C))/2 + Fintype.card S * log (Nat.card B) := by
  have hu : (0:ℝ) < Nat.card A := Nat.cast_pos.mpr Nat.card_pos
  have hv : (0:ℝ) < Nat.card B := Nat.cast_pos.mpr Nat.card_pos
  have hw : (0:ℝ) < Nat.card C := Nat.cast_pos.mpr Nat.card_pos
  let := Fintype.ofFinite B
  rw [freshX1158,Nat.card_prod,Nat.card_prod,Nat.card_prod,
    Nat.card_eq_fintype_card (α:=S × Bool → B),Fintype.card_fun,
    Fintype.card_prod,Fintype.card_bool,← Nat.card_eq_fintype_card]
  simp only [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity : ((Nat.card A:ℝ)) ≠ 0)
    hw.ne']
  rw [log_mul (by positivity) hw.ne',log_mul hu.ne' (by positivity),log_pow]
  push_cast
  ring

theorem withSpace1158 {S : Type} [Fintype S] (P : Finset Nat.Primes) (κ : ℝ) (m : S → ℝ) :
    Tendsto (fun b : ℕ => legCost1158 κ m b +
      κ/b * (Fintype.card S * log (Nat.card (letters996 P b)))) atTop (𝓝 (κ * ∑ s, m s/2)) := by
  have h := (limit1158 κ m).add ((letterLimit1158 P).const_mul (κ * Fintype.card S))
  rw [mul_zero,add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun b => by dsimp; ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.primeLimit1158
#print axioms Erdos366.Skeleton.Neutral.letterLimit1158
#print axioms Erdos366.Skeleton.Neutral.enlarged1158
#print axioms Erdos366.Skeleton.Neutral.withSpace1158
