import Q18ValEnlarge

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}
variable [IsGalois ℚ E] [Fintype ι] [DecidableEq ι] (τ : ι → Layer.Slot p E)
    (q : ι → ℕ) (F : Coordinates p E m) (u : Fin m → Tilt p)
    {b c : ι → Fin m → E} (B : Clearing p b) (C : Clearing p c)
    (i : ι) (d : ι → E)

/-- Clear the entire replacement relation by scaling the receiving row.
This scaling cancels from the adjusted colength. -/
theorem adjusted_move (hu : ∀ j, u j ≠ 0)
    (hb : Independent τ b) (hc : Independent τ c)
    (hd : d i ≠ 0) (hq : ∀ j, q j < q i → d j = 0) (ht : ∀ j, τ j ≠ τ i → d j = 0)
    (he : ∀ j, j ≠ i → c j = b j) (hi : c i = ∑ j, d j • b j)
    (hs : ∀ j, j ≠ i → C.scale j = B.scale j) :
    adjusted τ q F u C = adjusted τ q F u B + charge τ q i (d i) := by
  obtain ⟨w,z,hw,hz⟩ := common_multiple (fun j => C.scale i * d j / B.scale j)
  rw [← enlarge_adjusted τ q F u C i hu hc w hw]
  refine adjusted_integral τ q F u B (enlarge C i w hw) i d hu hb hc hd hq ht he hi ?_ z ?_
  · intro j hj
    exact (ite_eq_right hj).trans (hs j hj)
  · intro j
    change (if i = i then C.scale i * (w : E) else C.scale i) * d j = _
    rw [ite_eq_left rfl,hz j, mul_assoc (w : E), div_mul_cancel₀ _ (B.ne j), mul_comm (C.scale i),
      mul_assoc]

end
end Erdos366.Flag
