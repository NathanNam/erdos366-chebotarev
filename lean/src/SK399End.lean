import SK396Guard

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


omit [Fintype I] in
theorem marker399 (H b α ε κ M : ℝ) (hb : 0 < b) (hε : 0 ≤ ε)
    (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    let w := modeW291 P b true (sensorW210 P H b α ε)
    let ρ := pad w + (fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R T))
    ∀ (v : AbsoluteValue B ℝ) (z : Option ν[b] → B),
      (∀ o, v (z o) = Real.exp (-ρ o)) → ∀ i k,
        v (PowerPrice.mark (send290 (route290 P b) (z ∘ some)) i k) ≤ 1 := by
  intro w ρ v z hz i k
  unfold PowerPrice.mark
  split
  · exact (map_one v).le
  · rw [send290,route290,Finset.prod_singleton,Function.comp_apply,hz,Real.exp_le_one_iff]
    apply neg_nonpos.mpr
    change 0 ≤ ε * pen (P.weight i * Real.exp (-2*α)) b k.val + (κ/b)*0
    rw [mul_zero,add_zero]
    exact mul_nonneg hε (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_left ..))
      (by positivity))

theorem scalar399 {μ : Type} (U : Finset μ) (v : AbsoluteValue B ℝ)
    (σ : F →+* B) (z : Option μ → B) (hσ : ∀ a, v (σ a) ≤ 1) (r : Fˣ) :
    v (ev331 U σ z (MvPolynomial.C (r:F))) = 1 := by
  simp only [ev331,MvPolynomial.eval₂Hom_C]
  refine le_antisymm (hσ _) ?_
  have he : v (σ (r:F)) * v (σ (↑r⁻¹:F)) = 1 := by
    rw [← map_mul,← map_mul,Units.mul_inv,map_one,map_one]
  exact he.ge.trans (mul_le_of_le_one_right (v.nonneg _) (hσ _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marker399
#print axioms Erdos366.Skeleton.Neutral.scalar399
