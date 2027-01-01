import DC12Numbers

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts
open Erdos366.UniformStep (width)
variable {β E : Type} [Field E] [NumberField E] {G H : ℕ}
variable {σ : Type} [Fintype σ] {C : ℝ} {k e m : ℕ}
  {P : Pair β E → σ → List (Entry β E)} {D : Pair β E → ℕ → ℝ}
  {n : σ → ℕ} {T : σ → ℝ} {J : List (Pair β E)} {b c : Pair β E × Piece}

/-- The map is used only for pairs and pieces in the full pool. -/
def slot (J : List (Pair β E)) (P : Pair β E → σ → List (Entry β E))
    (D : Pair β E → ℕ → ℝ) (e k : ℕ) (a : Fin G) (b : Pair β E × Piece) :=
  mark (budget J P e k) a (G^2 + number J P D e k b)

theorem inside (all : ∀ i, i ∈ J) (he : 0 < e) (hb : b ∈ active P D e k) (G : ℕ) :
    G^2 + number J P D e k b < widthSlots G (budget J P e k) :=
  Nat.add_lt_add_left (number_lt all he hb) _

theorem distinct_slots (all : ∀ i, i ∈ J) (he : 0 < e) (a : Fin G) :
    Set.InjOn (slot J P D e k a) (active P D e k) := by
  intro b hb c hc eq
  have h := mark_eq a (inside all he hb G) (inside all he hc G) eq
  exact number_eq all he hb hc (Nat.add_left_cancel h)

theorem candidate_before (all : ∀ i, i ∈ J) (he : 0 < e) (a : Fin G) (j : Fin (G^2))
    (hb : b ∈ active P D e k) :
    candidate (budget J P e k) a j < slot J P D e k a b :=
  (mark_lt a (j.isLt.trans_le (Nat.le_add_right _ _)) (inside all he hb G)).mpr
    (j.isLt.trans_le (Nat.le_add_right _ _))

theorem slot_iff (all : ∀ i, i ∈ J) (he : 0 < e) (a : Fin G)
    (hb : b ∈ active P D e k) (hm : m ≤ k) :
    (slot J P D e k a b).val < a.rev.val * widthSlots G (budget J P e k) +
      (G^2 + budget J P e m) ↔ b ∈ active P D e m := by
  rw [slot,mark_val a (inside all he hb G),pack,Nat.add_lt_add_iff_left,
    Nat.add_lt_add_iff_left,number_iff all he hm]

theorem before_unused (all : ∀ i, i ∈ J) (he : 0 < e) (a : Fin G) (hm : m ≤ k)
    (hb : b ∈ active P D e m) (hc : c ∈ active P D e k) (later : c ∉ active P D e m) :
    slot J P D e k a b < slot J P D e k a c := by
  have lo := (slot_iff all he a (active_mono hm hb) hm).mpr hb
  have hi := mt (slot_iff all he a hc hm).mp later
  rw [Fin.lt_def]
  exact lt_of_lt_of_le lo (le_of_not_gt hi)

end
end Erdos366.GroupOrder
