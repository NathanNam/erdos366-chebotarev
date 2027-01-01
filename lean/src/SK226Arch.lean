import SK226Eval
import SK226Energy
import SK226Norm

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

open PowerPrice
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
  (d : PairData181)

local notation "E₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K E₀
local notation "U₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 11000000
set_option maxRecDepth 10000

theorem torus226 {F : Type} [Field F] (j : F →+* E₀) (τ : E₀ →+* ℂ)
    {T α b : ℝ} (hb : 0 < b) [Fintype (P.Assign b)] [Fintype (ν[b] → Bool)]
    (Y : Gauss.Trial F ν[b] (P.Assign b))
    (hY : extend197 j Y = (P.rig ι₀ 1 T true b).trial)
    (z : Option ν[b] → ℂ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-(0:ℝ))
      (fun l => 0 - b*sensorF210 P b α l))) :
    ∃ g : (ν[b] → Bool) → P.Assign b → ℝ, (∀ h x, 0 ≤ g h x + 0) ∧
      (𝔼 h, 𝔼 x, g h x) ≤ (Fintype.card D : ℝ) * Real.log (Nat.card (P.Assign b)) / 2 +
        b/2 * rate226 P α (τ.comp ι₀) ∧
      ∀ h x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom (τ.comp j)
        (fun o => (τ.comp j) (lift209 (sign226 F h) o) * z o) (padW226 Y x k)‖^2) ≤
        Real.exp (2*g h x) := by
  obtain ⟨hs,hm⟩ := radii226 P b α z hz
  let u := fun (h : ν[b] → Bool) (k : ν[b]) => if h k then -z (some k) else z (some k)
  let R := P.rig ι₀ 1 T true b
  refine ⟨fun h x => (Fintype.card D : ℝ) * Real.log (Nat.card (P.Assign b)) / 2 +
      b/2 * ∑ i, (P.weight i * Real.exp (-2*α)) * ‖R.signal τ (sig (u h)) i x‖ ^ 2,
    ?_, (average226 P τ T α b _ hs).le,?_⟩
  · intro h x
    have hl := Real.log_natCast_nonneg (Nat.card (P.Assign b))
    have hw := P.weight_pos
    rw [add_zero]
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg ?_))
    intro i _
    exact mul_nonneg (mul_nonneg (hw i).le (Real.exp_pos _).le) (sq_nonneg _)
  intro h x
  rw [extendSize226,hY]
  exact norm226 R τ x (u h) P.weight α b hb P.weight_pos (hm h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.torus226
