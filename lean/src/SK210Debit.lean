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

open PowerPrice
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} (S : Gauss.System e)
  (P : WindowPrice.Mux K A J D N)

omit [CharZero F] [IsAlgClosed F] in
theorem debitMean210 {ν Y : Type} [Finite Y] [Nonempty Y] [Finite ν]
    (R : Gauss.Trial F ν Y) (w : ν → ℝ) (v : FinPlace K) (t : ℝ) :
    S.mean v t (S.loss R w) =
      R.price S.arena S.cold w - S.mean v t (fun y => R.price S.arena (S.lab y) w) := by
  let f : S.Ω v t → ℝ := fun _ => R.price S.arena S.cold w
  let g : S.Ω v t → ℝ := fun y => R.price S.arena (S.lab y) w
  change S.mean v t (f-g) = _
  rw [map_sub]
  unfold f
  rw [Mean.const]

/-- Return to the uncharged weights on both sides. The price of doing
so depends on the total finite weight, never on the coefficient field. -/
theorem move210 (hs : S.Valid) (V : Finset (FinPlace K))
    {T b α ε κ : ℝ} (hb : 0 < b) (hε : 0 < ε) (hk : 0 < κ)
    {L : Type} [Field L] [NumberField L] (H B : InfinitePlace L → ℝ)
    (h : let R := (P.rig e 1 T true b).trial
         let w := sensorW210 P T b α ε
         let c := R.price S.arena S.cold w
         (∑ v ∈ V, v.place.weight * (c - S.mean v (κ/b)
           (fun y => R.price S.arena (S.lab y) w))) ≤
         ∑ v : InfinitePlace L, (Place.inf v).weight *
           (H v + (B v - c) + (κ/ε) *
             (R.price S.arena S.cold (w + (-ε) • sensorF210 P b α) - c))) :
    let R := P.rig e 1 T true b
    let u := wt (P.score 1 T 0 0) b
    R.debit S V (κ/b) u 0 ≤
      (∑ v : InfinitePlace L, (Place.inf v).weight * (H v + (B v - R.cold S u))) +
      (1 + (∑ v ∈ V, v.place.weight) + κ/ε) *
        R.drop S u (charges P.weight α b ε) := by
  intro R u
  have ht := R.debit_transfer hs V (div_pos hk hb) u
    (charges_zero P.weight α b ε) (charges_mono P.weight α hb hε.le)
  refine base210 L (fun v => H v + (B v - R.cold S u)) ?_ ht le_rfl
  refine le_trans ?_ (h.trans ?_)
  · exact le_of_eq (Finset.sum_congr rfl fun v _ =>
      congrArg (v.place.weight * ·) (debitMean210 S R.trial (sensorW210 P T b α ε) v (κ/b)))
  refine Finset.sum_le_sum fun v _ => le_of_eq ?_
  rw [uncharge210]
  change _ * (H v + (B v - _) + κ/ε * (R.cold S u - _)) = _
  dsimp only [System.coldPrice,sensorW210,u,R]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.debitMean210
#print axioms Erdos366.Skeleton.Neutral.move210
