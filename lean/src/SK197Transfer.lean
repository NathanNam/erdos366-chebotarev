import SK196Core
import OAI.NumberTheory.Beal.Gauss.Dominance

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

variable {K A : Type} [Field K] [NumberField K] [Field A]
  {i : K →+* A} (P : Gauss.System i)

/-- Transfer of a two-state formula. The first cold price may use a
different body at every infinite place. No claim about that body's
warm prices is required. -/
theorem transfer197 (V : Finset (FinPlace K)) {t q N : ℝ}
    (hq : 0 ≤ q) (hn : 0 < N)
    (g f : PriceAt P.B → ℝ) (c : ℝ) (H A' B : InfinitePlace K → ℝ)
    (g₂ f₂ : ℝ)
    (hg : ∀ v : FinPlace K, Mean.Bdd (fun s : P.Ω v t => g (P.lab s)))
    (hf : ∀ v : FinPlace K, Mean.Bdd (fun s : P.Ω v t => f (P.lab s)))
    (hw : ∀ (v : FinPlace K) (s : P.Ω v t), g (P.lab s) - g P.cold ≤ N * (f (P.lab s) - c))
    (hd : ∀ v, A' v - g P.cold ≤ N * (B v - c))
    (h₂ : g₂ - g P.cold ≤ N * (f₂ - c))
    (h : (∑ v ∈ V, v.place.weight *
        (g P.cold - P.mean v t (fun s => g (P.lab s)))) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        (t * (N * H v) + (A' v - g P.cold) + q * (g₂ - g P.cold))) :
    (∑ v ∈ V, v.place.weight * (c - P.mean v t (fun s => f (P.lab s)))) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        (t * H v + (B v - c) + q * (f₂ - c)) := by
  apply le_of_mul_le_mul_left _ hn
  refine le_trans ?_ (h.trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm N]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    have hm := Mean.mono (P.mean v t)
      (((Mean.Bdd.const c).sub (hf v)).smul N) ((Mean.Bdd.const (g P.cold)).sub (hg v))
      (fun s => by
        change N * (c - _) ≤ g P.cold - _
        rw [← neg_sub, mul_neg, ← neg_sub (g _), neg_le_neg_iff]
        exact hw v s)
    simpa only [Pi.smul_def,smul_eq_mul,Pi.sub_def,Mean.sub,Mean.const,Mean.mul] using hm
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm N]
    apply mul_le_mul_of_nonneg_left _ (Place.inf v).weight_pos.le
    rw [mul_add, mul_add, mul_left_comm N t, mul_left_comm N q]
    exact add_le_add (add_le_add le_rfl (hd v)) (mul_le_mul_of_nonneg_left h₂ hq)

/-- Rear and tolerance limits use just continuity of finite sums. -/
theorem pass197 {J : Type} {l : Filter J} [l.NeBot] (V : Finset (FinPlace K))
    (t q : ℝ) {c d : ℝ} {C D : J → ℝ}
    {w : FinPlace K → ℝ} {W : J → FinPlace K → ℝ}
    {h b : InfinitePlace K → ℝ} {H B : J → InfinitePlace K → ℝ}
    (hc : Tendsto C l (𝓝 c)) (hd : Tendsto D l (𝓝 d))
    (hw : ∀ v, Tendsto (fun j => W j v) l (𝓝 (w v)))
    (hh : ∀ v, Tendsto (fun j => H j v) l (𝓝 (h v)))
    (hb : ∀ v, Tendsto (fun j => B j v) l (𝓝 (b v)))
    (hp : ∀ᶠ j in l, (∑ v ∈ V, v.place.weight * (C j - W j v)) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        (t * H j v + (B j v - C j) + q * (D j - C j))) :
    (∑ v ∈ V, v.place.weight * (c - w v)) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        (t * h v + (b v - c) + q * (d - c)) := by
  refine le_of_tendsto_of_tendsto ?_ ?_ hp
  · exact tendsto_finsetSum _ fun v _ => (hc.sub (hw v)).const_mul _
  · exact tendsto_finsetSum _ fun v _ =>
      (((hh v).const_mul t |>.add ((hb v).sub hc)).add ((hd.sub hc).const_mul q)).const_mul _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transfer197
#print axioms Erdos366.Skeleton.Neutral.pass197
