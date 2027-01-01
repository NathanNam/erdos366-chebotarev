import SK210Budget
import SK210Warm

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

open PowerPrice Asymptotic
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.System e}
  (P : WindowPrice.Mux K A J D N) (Z : Gauss.Zoom S)

omit [CharZero F] [IsAlgClosed F] in
/-- The cardinal term from the square norm disappears for the actual
assignment alphabets. -/
theorem card210 (κ : ℝ) :
    (mk Z.U fun j => κ/Z.b j * (Real.log (Nat.card (P.Assign (Z.b j)))/2)) = 0 := by
  rw [mk_eq_zero]
  have h := ((P.tends_log_card.comp tendsto_natCast_atTop_atTop).comp Z.tendsto_b).const_mul (κ/2)
  rw [mul_zero] at h
  refine h.congr (fun j => ?_)
  simp only [Function.comp_apply, div_eq_mul_inv]
  ring

/-- The input L is a bound on the combined non-penalty cost, without the
assignment cardinal. It may depend on ε and on the current scale. -/
theorem zoom210 (v₀ : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T : ℝ in atTop, ∀ (V : Finset (FinPlace K)) (α κ : ℝ), 0 < κ →
    ∀ (g : ∀ v, Z.Z v κ → ℝ),
    (∀ v ∈ V, Mean.Bdd (g v)) →
    (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
      frozen Z (fun n => P.rig e 1 T true n) (P.score 1 T 0 0) -
      warm Z (fun n => P.rig e 1 T true n) (P.score 1 T 0 0) z) →
    ∀ (L : ℝ → ℕ → ℝ) (C : ℝ),
    (∀ ε, 0 < ε → (mk Z.U fun j => L ε (Z.b j)) ≤ const Z.U C) →
    (∀ ε, 0 < ε → ∀ n : ℕ, 0 < n →
      let R := P.rig e 1 T true n
      let u := wt (P.score 1 T 0 0) n
      R.debit S V (κ/n) u 0 ≤ L ε n + κ/n * (Real.log (Nat.card (P.Assign n))/2) +
        (1 + (∑ v ∈ V, v.place.weight) + κ/ε) *
          R.drop S u (charges P.weight α n ε)) →
    (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
       C + κ * ∑ i, P.weight i * lossRate α := by
  filter_upwards [sensorPayable210 P Z v₀ hs] with T hT
  intro V α κ hk g hb hg L C hL h
  refine pay210 Z.U hk (W := ∑ v ∈ V, v.place.weight)
    (Finset.sum_nonneg fun v _ => v.place.weight_pos.le) _
    (debitLower210 Z (fun n => P.rig e 1 T true n) (P.score 1 T 0 0) hs V hk g hb hg)
    (fun ε j => L ε (Z.b j) + κ/Z.b j * (Real.log (Nat.card (P.Assign (Z.b j)))/2))
    _ ?_ (hT α) (fun ε hε j => h ε hε (Z.b j) (Z.b_pos j))
  intro ε hε
  rw [mk_add,card210,add_zero]
  exact hL ε hε

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.card210
#print axioms Erdos366.Skeleton.Neutral.zoom210
