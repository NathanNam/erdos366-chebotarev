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

variable {K A X D ν : Type} [Field K] [Field A]
variable {k : ℕ} {f : X → D} {a : Plane} {L : Layout Plane X} {s : Finset Plane}
variable {T : X → MvPolynomial ν K} {h : D → Fin (k+1)}


theorem slice_sum {R : Type} [CommSemiring R] [Fintype D] (f : X → D) (k : ℕ)
    (T : X → R) : ∑ h, slice f k h T = tpow T k := by
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (hist (f ∘ x)) (Finset.mem_univ _)]
  · simp [slice]
  intro b _ he
  simp [slice,Ne.symm he]

theorem slice_map {R B : Type} [CommSemiring R] [CommSemiring B]
    (i : R →+* B) (f : X → D) (k : ℕ) (h : D → Fin (k+1)) (T : X → R) :
    i ∘ slice f k h T = slice f k h (i ∘ T) := by
  funext x
  simp [slice, tpow, tpi, apply_ite i]

theorem slice_words {R : Type} [CommMonoidWithZero R] [Fintype D] {U : X → R}
    (hn : slice f k h U ≠ 0) : (wordsOf h).Nonempty := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  refine ⟨f ∘ x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  by_contra he
  simp [slice,he] at hx

theorem hist_at (hf : L.At a f) (k : ℕ) :
    (L.pow k).At a (fun x => hist (f ∘ x)) := by
  intro x y he
  exact congrArg hist (show f ∘ x = f ∘ y from funext fun j => hf _ _ (he j))

theorem project_le [Finite X] {v : AbsoluteValue K ℝ} (Q : PlanePrice v)
    (hf : L.At a f) (k : ℕ) (h : D → Fin (k+1)) (U : X → K) :
    Q.val (L.pow k) (slice f k h U) ≤ Q.val (L.pow k) (tpow U k) := by
  let g := fun x : Fin k → X => if hist (f ∘ x) = h then (1:K) else 0
  have hg : (L.pow k).At a g := by
    intro x y he
    have ht : hist (f ∘ x) = hist (f ∘ y) := hist_at hf k x y he
    simp only [g,ht]
  apply Q.val_le_of_pull_mul (L.pow k).local_id hg.pure
  · intro x
    unfold g
    split <;> simp
  intro x
  simp [slice,g]

end
end Erdos366.Empirical
