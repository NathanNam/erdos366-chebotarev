import B211Assemble
namespace Erdos366.Prices.LocalCost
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

variable {A K X : Type} [Field A] [Field K] [Finite X]
variable {L : Layout Plane X} {s : Finset Plane}

/-- Pick a nonzero summand at any local price, retaining its scalar. -/
theorem local_witness {v : AbsoluteValue A ℝ} (Q : PlanePrice v)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (i : K →+* A) (B : Finset (Place K)) (c : Place K → K)
    (V : X → K) (Y : Place K → X → K) (h : corrected B c V Y ≠ 0) :
    let E := circleWidth s * Real.log (B.card + 1 : ℝ)
    Q.real L (i ∘ corrected B c V Y) ≤ Q.real L (i ∘ V) + E ∨
      ∃ u ∈ B, Y u ≠ 0 ∧ Q.real L (i ∘ corrected B c V Y) ≤
        Q.real L (i (-(c u)) • (i ∘ Y u)) + E := by
  let T : Option B → X → A := fun o => o.elim (i ∘ V)
    (fun v => (-i (c v)) • (i ∘ Y v))
  have he : (∑ j, T j) = i ∘ corrected B c V Y := by
    rw [Fintype.sum_option]
    change (i ∘ V) + (∑ v : B, (-i (c v)) • (i ∘ Y v)) = _
    have hev : (∑ v : B, (-i (c v)) • (i ∘ Y v)) =
        ∑ v ∈ B, (-i (c v)) • (i ∘ Y v) :=
      Finset.sum_attach B (fun v => (-i (c v)) • (i ∘ Y v))
    rw [hev]
    funext x
    simp [corrected, Finset.sum_apply, map_sum, sub_eq_add_neg, Finset.sum_neg_distrib]
  obtain ⟨j,hj,hb⟩ := Q.exists_term_real hs hL (T := T)
    (by rw [he]; exact Cut.embed_ne i h)
  rw [he, Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one,
    ← circleWidth_eq_flat] at hb
  cases j with
  | none => exact Or.inl hb
  | some u =>
    have ht : i ∘ Y u ≠ 0 := fun e => hj (by simp only [T,Option.elim_some,e,smul_zero])
    have hy : Y u ≠ 0 := fun e => ht (by funext x; simp [e])
    rw [show T (some u) = i (-(c u)) • (i ∘ Y u) by simp [T]] at hb
    exact Or.inr ⟨u,u.property,hy,hb⟩

end
end Erdos366.Prices.LocalCost
