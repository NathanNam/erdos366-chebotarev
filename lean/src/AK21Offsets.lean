import AK21Plan

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]

def owner : {k m : ℕ} → Plan k m → Fin m → ℕ
  | _, _, .one _ => fun _ => 0
  | _, _, .snoc (k := h) (n := n) P _ =>
    Fin.append (owner P) (fun _ : Fin n => h)

theorem read_depth (P : Plan k m) (t : ℕ → ℝ) (i : Fin m) :
    owner P i < k ∧ shifted P t i = t (owner P i) + shifted P 0 i := by
  induction P with
  | one w => simp [owner,shifted]
  | @snoc k m n P w ih =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [owner,shifted,Fin.append_left]
      exact ⟨Nat.lt_succ_of_lt (ih j).1,(ih j).2⟩
    · simp [owner,shifted,Fin.append_right]

/-- Every finite bound admits offsets, including when some widths are zero. -/
theorem feasible (P : Plan k m) (M : ℝ) (hM : 0 ≤ M) :
    ∃ t : ℕ → ℝ, Gaps k M t ∧ (∀ i, 0 ≤ shifted P t i) := by
  let C := ‖shifted P 0‖
  let t (j : ℕ) := C + M * ((k:ℝ) - j)
  refine ⟨t,fun j _ => ?_,fun i => ?_⟩
  · simp only [t,Nat.cast_add,Nat.cast_one]
    apply le_of_eq
    ring
  · obtain ⟨hi,he⟩ := read_depth P t i
    rw [he]
    have hw : |shifted P 0 i| ≤ C := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (shifted P 0) i
    have ha : (owner P i:ℝ) < k := by exact_mod_cast hi
    have hb : C ≤ t (owner P i) := le_add_of_nonneg_right
      (mul_nonneg hM (sub_nonneg.mpr ha.le))
    linarith only [hb,hw,neg_le_abs (shifted P 0 i)]

end
end Erdos366.ManyBlocks

