import E59Wire

namespace Erdos366.Empirical
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Erdos366.Prices.Other
open Erdos366.Prices.LocalCost
open Erdos366.Prices

variable {K D : Type} [Field K] [Fintype D] {k : ℕ} {h : D → Fin (k+1)}
variable {v : AbsoluteValue K ℝ}


theorem priced_slice (P : PlanePrice v) (a b : Plane) (hh : (wordsOf h).Nonempty) :
    P.val ((Layout.wire a b D).pow k) (slice Prod.fst k h (wire D K)) =
      ↑(dist a b * Real.log (wordsOf h).card) := by
  let Y := ↥(wordsOf h)
  let : Nonempty ↥(wordsOf h) := hh.to_subtype
  have hl : (Layout.wire a b Y).Local ((Layout.wire a b D).pow k) (pairWords h) := by
    intro s x y he j
    exact ⟨fun h1 => congrArg (fun z : Y => z.val j) (he.1 h1),
      fun h2 => congrArg (fun z : Y => z.val j) (he.2 h2)⟩
  have he : P.val (Layout.wire a b Y) (wire Y K) =
      ↑(dist a b * Real.log (wordsOf h).card) := by
    rw [P.val_wire,Flat.Cap.width_pair,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [← he]
  refine le_antisymm (P.val_le_of_push hl ?_)
    (P.val_le_of_pull hl fun y => (paired_wire h K y).symm)
  intro x
  by_cases hx : ∃ y, pairWords h y = x
  · obtain ⟨y,rfl⟩ := hx
    rw [paired_wire]
    simp [Y,Function.Injective.eq_iff (pair_injective h)]
  have hz : slice Prod.fst k h (wire D K) x = 0 := by
    by_contra hn
    exact hx (range_of_ne hn)
  rw [hz]
  exact (Finset.sum_eq_zero fun y _ => ite_eq_right (fun h1 => hx ⟨y,h1⟩)).symm


end
end Erdos366.Empirical
