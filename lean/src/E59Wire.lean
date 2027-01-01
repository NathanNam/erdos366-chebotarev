import E59Slice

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


def pairWords (h : D → Fin (k+1)) (y : ↥(wordsOf h) × ↥(wordsOf h)) :
    Fin k → D × D := fun j => (y.1.val j, y.2.val j)

theorem pair_injective (h : D → Fin (k+1)) : Function.Injective (pairWords h) := by
  intro x y he
  exact Prod.ext (Subtype.ext (funext fun j => congrArg Prod.fst (congrFun he j)))
    (Subtype.ext (funext fun j => congrArg Prod.snd (congrFun he j)))

theorem paired_wire (h : D → Fin (k+1)) (K : Type) [Field K] (y : ↥(wordsOf h) × ↥(wordsOf h)) :
    slice Prod.fst k h (wire D K) (pairWords h y) = wire ↥(wordsOf h) K y := by
  have hc : hist (Prod.fst ∘ pairWords h y) = h := (Finset.mem_filter.mp y.1.property).2
  rw [slice,ite_eq_left hc,tpow_apply]
  by_cases he : y.1 = y.2
  · simp [pairWords,wire,he]
  have hne : y.1.val ≠ y.2.val := mt Subtype.ext he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pairWords,wire,hj])]
  simp [wire,he]

theorem range_of_ne {x : Fin k → D × D} (hx : slice Prod.fst k h (wire D K) x ≠ 0) :
    ∃ y, pairWords h y = x := by
  have hf : hist (Prod.fst ∘ x) = h := by
    by_contra hn
    simp [slice,hn] at hx
  let w : ↥(wordsOf h) := ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
  refine ⟨(w,w),funext fun j => Prod.ext rfl ?_⟩
  change (x j).1 = (x j).2
  by_contra hn
  apply hx
  rw [slice,ite_eq_left hf,tpow_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [wire,hn])


end
end Erdos366.Empirical
