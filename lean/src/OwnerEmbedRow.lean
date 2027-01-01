import OwnerEmbedFrame

/-! Compute the ideal row of a scalar input on the full symmetric
output. These are the coefficients used in the actual squared norm. -/

namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Net
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Ortho Finset
variable {A : Net K Z n} {r : InfinitePlace K → A.S → ℝ}

theorem row_zero (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ) (s : A.S)
    (h : ∀ j, A.X (.inr s) (.inl j) = 0) (j : Fin (n+1)) :
    Inputs.idealRow (fun l => limitRows A r τ (.inr s) l) (.inl j) = 0 := by
  change (∑ l : Fin (n+1), limitRows A r τ (.inr s) (.inl l) *
    powerMatrix n (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1) l j) = _
  simp [row_entry,h]

theorem row_eval (τ : K →ₐ[ℚ] ℂ) (s : A.S) (g : Aut K) (i : Fin (n+1))
    (hp : ∀ u, r u s = gs n (costAt x y u g) i.val)
    (h : ∀ j, A.X (.inr s) (.inl j) = mono n x y c d g i j) (j : Fin (n+1)) :
    let X := τ (g.symm x)
    let Y := τ (g.symm y)
    let C := τ (g.symm c)
    let D := τ (g.symm d)
    Inputs.idealRow (fun l => limitRows A r τ (.inr s) l) (.inl j) =
      (Real.exp (-gs n (Real.log (hexNorm X Y)) i.val) : ℂ) *
        powerMatrix n (hexA X Y) (hexB Y) (hexA C D) (hexB D) i j := by
  dsimp only
  change (∑ l : Fin (n+1), limitRows A r τ (.inr s) (.inl l) *
    powerMatrix n (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1) l j) = _
  simp only [row_entry,h,mapped_price s g i hp,mapped_mono,mul_assoc,← mul_sum]
  rw [← Matrix.mul_apply,hex_right]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms row_zero
#print axioms row_eval
