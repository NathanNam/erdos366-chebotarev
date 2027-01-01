import T5Shared

namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem cancel_real {x y : WithBot ℝ} {r s : ℝ} (h : x + ↑r ≤ y + ↑s) :
    x ≤ y + ↑(s-r) := by
  have ht := add_le_add h (le_refl (↑(-r) : WithBot ℝ))
  simpa only [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero,
    add_zero, sub_eq_add_neg] using ht

variable [Finite X] [Finite D] [Nonempty D]

/-- Use any cyclic structure on the alphabet. The inequality itself does
not mention the choice. The second tensor is the diagonal label over A. -/
theorem one_site (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane X) (F : X → K) (f : X → D) {A : Finset Plane}
    (ha : A.Nonempty) (hr : Readable L F f A) (b : Plane) :
    cost P L F f b ≤ P.val L F +
      ↑((circleWidth (insert b A) - circleWidth A) * Real.log (Nat.card D)) := by
  let := Fintype.ofFinite D
  let : NeZero (Fintype.card D) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin D).addCommGroup
  let j := Classical.choice ha.to_subtype
  have local_j : (sites A D).At j.val (fun g => g j) := fun _ _ h => h j rfl
  have h := finite_left hv P L (sites A D) F (shared ↥A D K) f local_j b
  rw [cost_fst hv, base_shared hv P D ha, mixed_shared hv P L F f hr j b] at h
  rw [sub_mul]
  exact cancel_real h

end
end Erdos366.Prices.Tap
