import SK197Stage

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

variable {K ν X : Type} [Field K] [NumberField K] [Finite ν] [Fintype X] [Nonempty X]
    (D : PairData181) (e : K →+* Qbar) (T : Gauss.Trial K ν X)
    (W : InfinitePlace K → X → T.gears.idx → MvPolynomial (Option ν) K)
    {κ b ε : ℝ} (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε)
    (w f : ν → ℝ) (s : InfinitePlace K → ν → ℝ) (M H : InfinitePlace K → ℝ)
    (C : ℝ)
variable (B : InfinitePlace K → Body (system196 D (RingHom.id K) e).cold.lab X)
    (he : ∀ v x, atOne (W v x) = T.gears.coeff x)
    (hc : ∀ v, (deform197 T (W v)).mapCoeff ((system196 D (RingHom.id K) e).arena.eval (pad w + fun o : Option ν => (κ/b) * o.elim (-M v) (s v))) ∈ (B v).lower)
    (ha : ∀ (v : InfinitePlace K) (z : Option ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
      ∃ g : X → ℝ, (∀ x, 0 ≤ g x + C) ∧ (𝔼 x, g x) ≤ H v ∧
        ∀ x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom v.embedding z (W v x k)‖^2) ≤ Real.exp (2*g x))
    (V : Finset (FinPlace K))
variable [cost : Costs]
include cost
set_option maxHeartbeats 9200000
set_option maxRecDepth 10000
include hk hb hε he hc ha

/-- Two-state estimate on trial prices. The deformation has no unit
requirement. The one-copy assignment majorants may have either sign.
Both concentration errors have been removed. -/
theorem rear197 :
    let J := T.price (system196 D (RingHom.id K) e).arena
    let c := J (system196 D (RingHom.id K) e).cold w
    (∑ v ∈ V, v.place.weight * (c - (system196 D (RingHom.id K) e).mean v (κ/b)
      (fun y => J ((system196 D (RingHom.id K) e).lab y) w))) ≤
    ∑ v : InfinitePlace K, (Place.inf v).weight *
      ((κ/b) * (Real.log (Nat.card X)/2 + H v) +
      ((Body.view (system196 D (RingHom.id K) e).cold.lab T.tap + B v).cost T.env - c) +
      (κ/ε) * (J (system196 D (RingHom.id K) e).cold (w + (-ε) • f) - c)) := by
  let P := system196 D (RingHom.id K) e
  let J := T.price P.arena
  let A := fun v => Body.view P.cold.lab T.tap + B v
  let pay := fun (δ : ℝ) (v : InfinitePlace K) =>
    Real.log (Nat.card X)/2 + (1+δ)*H v + δ*C
  let shift := w + (-ε) • f
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp : Gauss.Core P := core196 D _ _
  have hpay (v) : Tendsto (fun δ => pay δ v) (𝓝[>] 0)
      (𝓝 (Real.log (Nat.card X)/2 + H v)) := by
    simpa only [add_zero,zero_mul,one_mul] using
      ((((h0.const_add 1).mul_const (H v)).const_add (Real.log (Nat.card X)/2)).add
        (h0.mul_const C))
  refine pass197 (l := 𝓝[>] (0:ℝ)) V (κ/b) (κ/ε)
    (C := fun δ => J P.cold w - δ) (D := fun _ => J P.cold shift)
    (W := fun _ v => P.mean v (κ/b) (fun y => J (P.lab y) w))
    (H := pay) (B := fun _ v => (A v).cost T.env)
    (by simpa using h0.const_sub (J P.cold w)) tendsto_const_nhds
    (fun _ => tendsto_const_nhds) hpay (fun _ => tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨R,hR⟩ := T.env.rows_exists
  have tend (v) : Tendsto (fun r => ((A v).backed R r).ord - r*R.base)
      atTop (𝓝 ((A v).cost T.env)) := by
    have sep : (A v).Sep :=
      (Body.sep_view (V := T.tap) (fun _ _ => T.sep _ _)).add_right _
    rw [← hR]
    exact Costs.tendsto_cost R sep
  refine pass197 (l := atTop) V (κ/b) (κ/ε)
    (C := fun r => T.stage P.arena R r P.cold w - δ)
    (D := fun r => T.stage P.arena R r P.cold shift)
    (W := fun r v => P.mean v (κ/b) (fun y => T.stage P.arena R r (P.lab y) w))
    (H := fun _ => pay δ)
    (B := fun r v => ((A v).backed R r).ord - r*R.base)
    ((T.tendsto_stage _ hR.symm _ _).sub_const δ)
    (T.tendsto_stage _ hR.symm _ _)
    (fun v => hp.tendsto_stage T hR.symm w v _) (fun _ => tendsto_const_nhds)
    tend ?_
  exact stage197 D e T W hk hb hε w f s M H C B he hc ha V R hδ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rear197
