import SK226Raw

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

omit [Nonempty X] in
/-- Replace a cost invariant under complex conjugation by its exact
normalized average over the infinite places of an extension. -/
theorem places226 {F : Type} [Field F] [NumberField F] (i : K →+* F) (α : ℝ) :
    (∑ v : InfinitePlace F, (Place.inf v).weight * rate226 P α (v.embedding.comp i)) =
    𝔼 τ : K →+* ℂ, rate226 P α τ := by
  let f := fun v : InfinitePlace F => rate226 P α (v.embedding.comp i)
  have hv : (𝔼 τ : F →+* ℂ, f (.mk τ)) = ∑ v, (Place.inf v).weight * f v := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
      ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
    exact mul_div_right_comm _ _ _
  apply hv.symm.trans
  rw [← Emb.expect_comp i]
  refine Finset.expect_congr rfl fun τ _ => ?_
  have hn (a : K) : ‖((InfinitePlace.mk τ).embedding.comp i) a‖ = ‖(τ.comp i) a‖ := by
    rw [RingHom.comp_apply, InfinitePlace.norm_embedding_eq]
    rfl
  simp only [f,rate226,power226,hn]

def bill226 (b α κ : ℝ) : ℝ :=
  κ/b * ((Fintype.card D : ℝ) * Real.log (Nat.card (P.Assign b)) / 2) +
    κ/2 * 𝔼 τ : K →+* ℂ, rate226 P α τ

omit [Nonempty X] in
theorem billExact226 {F : Type} [Field F] [NumberField F] (i : K →+* F)
    (α κ : ℝ) {b : ℝ} (hb : 0 < b) :
    (∑ v : InfinitePlace F, (Place.inf v).weight * (κ/b *
      ((Fintype.card D : ℝ) * Real.log (Nat.card (P.Assign b)) / 2 +
        b/2 * rate226 P α (v.embedding.comp i)))) = bill226 P b α κ := by
  unfold bill226
  rw [← places226 P i α]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,Place.sum_weight_inf,one_mul,Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun v _ => ?_)
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.places226
#print axioms Erdos366.Skeleton.Neutral.bill226
#print axioms Erdos366.Skeleton.Neutral.billExact226
