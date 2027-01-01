import SK196System
import OAI.NumberTheory.Beal.Gauss.BatchArch
import OAI.NumberTheory.Beal.Cone.Ordinary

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

variable {L : PriceModel} {X : Type} [Finite X]

/-- Adjoin the rear taps to the front view. Only the larger family
generates the body. Its simulated subfamily need not supply a unit. -/
theorem backed197 (V : View Plane X) (b : Body L X) (t : Fam L.K X)
    (R : Rows X) (r : ℝ) (ht : t ∈ b.lower) :
    (Fam.view L.K (V ⊔ R.backs r)).tmul t ∈ ((Body.view L V + b).backed R r).lower := by
  rw [Body.backed, add_right_comm, ← Body.view_sup]
  rw [((Body.view_gen L _).add b.out_gen)]
  exact (Fam.sim_refl _).tmul (b.out_gen.sim ht)

omit [Finite X] in
/-- Restricting to the chosen words preserves membership via local
simulation in each position. No independence of the words is assumed. -/
theorem lowerBatch197 (b : Body L X) (t : Fam L.K X)
    (ht : t ∈ b.lower) {n : ℕ} (s : Finset (Fin n → X)) :
    t.batch s ∈ (b.batch s).lower := by
  rw [b.out_gen.batch s]
  exact Fam.Sim.tpi fun i : Fin n =>
    (b.out_gen.sim ht).comap (fun w : s => w.val i)

/-- A nonzero total permits comparison of the real prices after
applying the kernel inequality for the extended prices. -/
theorem realMember197 (b : Body L X) (t : Fam L.K X)
    (ht : t ∈ b.lower) (hn : t.total ≠ 0) :
    L.price.real t.lay t.total ≤ b.ord := by
  rw [← WithBot.coe_le_coe, ← L.price.val_eq_real _ hn]
  exact (Cone.Proof.val_le_of_sim (L := L) (b.out_gen.sim ht)).trans
    (L.price.val_le_real ..)

/-- Bound the raw restricted tensor by the backed body's ordinary
price, even when the cold comparison body includes extra coordinates. -/
theorem cold197 [Nonempty X] [Costs] (b : Body L X) (t : Fam L.K X)
    (R : Rows X) (r : ℝ) (ht : t ∈ (b.backed R r).lower) {n : ℕ}
    {s : Finset (Fin n → X)} (hs : s.Nonempty) (hn : (t.batch s).total ≠ 0) :
    L.price.real (t.batch s).lay (t.batch s).total ≤ n * (b.backed R r).ord :=
  (realMember197 _ _ (lowerBatch197 _ _ ht s) hn).trans (Costs.ord_batch_le b R r hs)

/-- Evaluate the raw tape over the source ring and map its total in
one step. Only the evaluated, untapped family needs a simulation. -/
theorem rawCold197 [Nonempty X] [Costs] {K : Type} [CommSemiring K]
    (V : View Plane X) (b : Body L X) (t : Fam K X) (φ : K →+* L.K)
    (R : Rows X) (r : ℝ) (ht : t.mapCoeff φ ∈ b.lower) {n : ℕ}
    {s : Finset (Fin n → X)} (hs : s.Nonempty)
    (hn : φ ∘ (((Fam.view K (V ⊔ R.backs r)).tmul t).batch s).total ≠ 0) :
    L.price.real (((Fam.view K (V ⊔ R.backs r)).tmul t).batch s).lay
      (φ ∘ (((Fam.view K (V ⊔ R.backs r)).tmul t).batch s).total) ≤
      n * ((Body.view L V + b).backed R r).ord := by
  have h : (((Fam.view L.K (V ⊔ R.backs r)).tmul (t.mapCoeff φ)).batch s).total =
      φ ∘ (((Fam.view K (V ⊔ R.backs r)).tmul t).batch s).total :=
    funext fun j => Fam.total_batch_map t φ s j
  rw [← h] at hn ⊢
  exact cold197 _ _ R r (backed197 V b _ R r ht) hs hn

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.backed197
#print axioms Erdos366.Skeleton.Neutral.lowerBatch197
#print axioms Erdos366.Skeleton.Neutral.realMember197
#print axioms Erdos366.Skeleton.Neutral.cold197
#print axioms Erdos366.Skeleton.Neutral.rawCold197
