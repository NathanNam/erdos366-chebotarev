import OwnerEmbedFrame

/-! Compute the entries from the original inputs to an added
scalar output, including the diagonal price and projection sign. -/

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

theorem column_zero (hc : A.Corner) (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ)
    (s : A.S) (h : ∀ j, A.X (.inl j) (.inr s) = 0) (j : Fin (n+1)) :
    limitRows A r τ (.inl j) (.inr s) = 0 := by
  rw [Ortho.column hc]
  simp [vector,h]

theorem column_eval (hc : A.Corner) (τ : K →ₐ[ℚ] ℂ) (s : A.S)
    (g : Aut K) (i : Fin (n+1))
    (hp : ∀ u, r u s = gs n (costAt x y u g) i.val)
    (h : ∀ j, A.X (.inl j) (.inr s) = -mono n d (-y) (-c) x g j i)
    (j : Fin (n+1)) :
    let X := τ (g.symm x)
    let Y := τ (g.symm y)
    let C := τ (g.symm c)
    let D := τ (g.symm d)
    limitRows A r τ (.inl j) (.inr s) =
      -((Real.exp (-gs n 0 j.val) : ℂ) *
        powerMatrix n (hexB D) (-(hexB Y)) (-(hexA C D)) (hexA X Y) j i *
        (Real.exp (gs n (Real.log (hexNorm X Y)) i.val) : ℂ)) := by
  dsimp only
  rw [Ortho.column hc,← hex_left,Matrix.mul_apply,mul_sum,sum_mul,← sum_neg_distrib]
  apply sum_congr rfl
  intro l _
  simp only [initial_correct hc,vector,h,map_neg,mapped_price s g i hp,mapped_mono]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms column_zero
#print axioms column_eval
