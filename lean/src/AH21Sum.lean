import AH21Once

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.Layer
variable {p : Nat.Primes} {E ι : Type} [Field E] {n : ℕ}
  (τ : ι → Layer.Slot p E) (q : ι → ℕ)
  (b c : ι → Fin n → E)
variable [Fintype ι]

def correction :=
  ∑ t ∈ occupied τ, increment t (factorAt τ q b c t)

omit [Fintype ι] in
theorem left_free (h : filtered τ q b c) : Independent τ b :=
  fun i => (h (τ i)).1

omit [Fintype ι] in
theorem right_free (h : filtered τ q b c) : Independent τ c :=
  fun i => (h (τ i)).2.1

variable [NumberField E] [IsGalois ℚ E]
  (F : Coordinates p E n) (d : Fin n → ℝ)

theorem patch_cost (h : filtered τ q b c) (S : Finset (Layer.Slot p E)) :
    signedCost τ q F (patch τ b c S) d =
      signedCost τ q F b d + ∑ t ∈ S, increment t (factorAt τ q b c t) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : patch τ b c ∅ = b := by ext i j; simp [patch]
    rw [h0,Finset.sum_empty,add_zero]
  | @insert t S ht ih =>
    have ha := patch_out τ b c S t ht
    have hz := patch_in τ b c (insert t S) t (Finset.mem_insert_self _ _)
    have e := one_slot τ q _ _ F d t
      (patch_independent τ b c S (left_free _ _ _ _ h) (right_free _ _ _ _ h))
      (patch_off τ b c S t) (by rw [ha,hz]; exact h t)
    rw [e,ih,Finset.sum_insert ht]
    unfold factorAt
    rw [ha,hz]
    exact add_right_comm _ _ _ |>.trans (add_assoc _ _ _)

theorem all_slots (h : filtered τ q b c) :
    signedCost τ q F c d = signedCost τ q F b d + correction τ q b c := by
  have a := patch_cost τ q b c F d h (occupied τ)
  rw [patch_all] at a
  exact a

end
end Erdos366.GraphLift
