import T18Real
import T18Readings

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

variable [IsGalois ℚ E] [Fintype ι] (τ : ι → Layer.Slot p E)
  (q : ι → ℕ) (F : Coordinates p E m) (b : ι → Fin m → E)

theorem cleared_step (C : Clearing p b) (hb : Independent τ b)
    (u : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0) :
    adjusted (down τ) q (conjugate (step p E) F) (fun j => u j ^ p.val) C =
      (p.val:ℝ) * adjusted τ q F u C := by
  classical
  have h := shifted_step C.lift F u (fun i j => step_rep (C.rep i j))
  unfold adjusted
  rw [colength_step τ _ _ h (cleared_pivots τ F u hu hb C) q, mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Erdos366.Flag.charge, Erdos366.Flag.charge, discount_down]
  change (q i:ℝ) * ((p.val * ((p.val:ℝ)^(-(τ i).1))) * (-Real.log ‖(τ i).2 (C.scale i)‖)) = _
  ring

theorem signed_step_cost (hb : Independent τ b) (d : Fin m → ℝ) :
    signedCost (down τ) q (conjugate (step p E) F) b (fun j => (p.val:ℝ)*d j) =
      (p.val:ℝ) * signedCost τ q F b d :=
  signed_power τ (down τ) q F _ b hb (independent_down τ b hb)
    (cleared_step τ q F b (standard p b) hb) d

end
end Erdos366.Transport
