import SpliceFloor

/-! Count auxiliary lines without deciding any frequency predicates. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset Net

theorem phase_length {C : Type} [Fintype C] (d : Listing C) (j : ℕ) (b : Bool)
    (l h : ℕ) : (phase (d.seq j b) b l h).length ≤ Fintype.card C := by
  rw [phase,List.length_map,← List.toFinset_card_of_nodup (d.unique j b)]
  exact card_le_univ _

theorem schedule_length {C : Type} [Fintype C] (d : Listing C) (n J j : ℕ) :
    (schedule d n J j).length ≤ 2 * Fintype.card C * j := by
  induction j with
  | zero => simp [schedule]
  | succ j ih =>
    rw [schedule,List.length_append,List.length_append,Nat.mul_succ]
    have hi := phase_length d j true (Interlace.mesh n J j) (Interlace.mesh n J (j+1))
    have hd := phase_length d j false (Interlace.mesh n J j) (Interlace.mesh n J (j+1))
    omega

theorem count_more (p : Z → Spec) (cl : Z → Aut K) (x y c d : K)
    (A : Net K Z n) (v : State Z n) (es : List (Event (Aut K))) :
    Fintype.card (Net.extend p cl x y c d A v es).S ≤
      Fintype.card A.S + es.length * (n+1) := by
  induction es generalizing v A with
  | nil => simp [Net.extend]; exact le_rfl
  | cons e es ih =>
    rw [Net.extend,List.length_cons,Nat.succ_mul]
    refine (ih _ _).trans ?_
    have ha : Fintype.card (e.Aux p cl n) ≤ n+1 := by
      simpa using Fintype.card_le_of_injective (fun i : e.Aux p cl n => i.val) Subtype.val_injective
    have he : Fintype.card (A.add p cl x y c d v e).S =
        Fintype.card A.S + Fintype.card (e.Aux p cl n) := Fintype.card_sum
    rw [he]
    omega

theorem count (x y c d : K) (d₀ : Listing (Aut K)) (n J : ℕ) :
    Fintype.card (construct x y c d n J d₀).S ≤ 2 * Fintype.card (Aut K) * J * (n+1) := by
  refine (count_more allPieces label x y c d (beginNet K (Samples K) n)
    (start allPieces n) (schedule d₀ n J J)).trans ?_
  rw [show Fintype.card (beginNet K (Samples K) n).S = 0 from (show Fintype.card Empty = 0 by simp),
    zero_add]
  exact Nat.mul_le_mul_right _ (schedule_length d₀ n J J)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms count
