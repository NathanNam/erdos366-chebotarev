import SK396End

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


open Erdos366.Prices.Cut
open Gauss PowerPrice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K X J I F B : Type} [Field K] [Field B] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J I N)
local notation "ν[" b "]" => Var (P.Assign b) P.Term
set_option maxHeartbeats 5500000

variable [Fintype I]


theorem gap413 (κ M δ : ℝ) (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α ε : ℝ,
    let w := modeW291 P b true (sensorW210 P H b α ε)
    let ρ := pad w + (fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R T))
    ∀ (i : I) (j : Fin (N+1)), max 0 (κ*M)/b + 11*(δ/b) < ρ (some (pulse290 P b i j)) := by
  let s := targets384 C R T
  filter_upwards [margin395 P 1 (max 0 (κ*M)+11*δ) (fun i j => κ*s i j)] with H hH
  intro b hb α ε w ρ i j
  have hh := hH b hb α ε i j
  change _ < w (pulse290 P b i j) + (κ/b) * s i j
  calc
    _ = (max 0 (κ*M) + 11*δ)/b := by ring
    _ ≤ max 0 (1*(max 0 (κ*M)+11*δ))/b :=
      div_le_div_of_nonneg_right (by rw [one_mul]; exact le_max_right ..) hb.le
    _ < _ := by
      rw [show (κ/b) * s i j = (1/b)*(κ*s i j) by ring]
      exact hh

omit [Fintype I] in
theorem exponent413 (κ M δ b a : ℝ) (hb : 0 < b)
    (ha : max 0 (κ*M)/b + 11*(δ/b) < a) :
    max 1 (Real.exp (-((κ/b)*(-M)))) * Real.exp (-a) * Real.exp (δ/b)^11 < 1 := by
  have he : max 1 (Real.exp (-((κ/b)*(-M)))) = Real.exp (max 0 (κ*M)/b) := by
    rw [show -((κ/b)*(-M)) = κ*M/b by ring]
    rcases le_total 0 (κ*M) with h | h
    · rw [max_eq_right h,max_eq_right (Real.one_le_exp_iff.mpr (div_nonneg h hb.le))]
    · rw [max_eq_left h,zero_div,Real.exp_zero,
        max_eq_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg h hb.le))]
  rw [he,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
  norm_num
  linarith only [ha]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gap413
#print axioms Erdos366.Skeleton.Neutral.exponent413
