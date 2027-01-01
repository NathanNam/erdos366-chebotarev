import A57Gauss

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K X Y U : Type} [Field K] [Fintype X] [Fintype Y] [Fintype U]
  {a : AbsoluteValue K ℝ}

/-- One integral matrix at H decreases the local price even in the
presence of arbitrary other legs. The identity on U preserves all taps. -/
theorem kernel_bound (p : FlexPrice S a)
    (L : OAI.NumberTheory.Transcendence.Tensor.Layout S U) (H : S)
    (T : Matrix Y X K) (hi : ∀ j k, a (T j k) ≤ 1)
    (r : U → X → K) (s : U → Y → K) (hs : ∀ u, T *ᵥ r u = s u) :
    p.val (L.prod (.atom H Y)) (Function.uncurry s) ≤
      p.val (L.prod (.atom H X)) (Function.uncurry r) := by
  classical
  let I := L.prod (.atom H X)
  let J := L.prod (.atom H Y)
  have h : (I.prod J).At H (fun q => T q.2.2 q.1.2) := by
    intro q t he
    exact congrArg₂ T (he.2.2 rfl) (he.1.2 rfl)
  have h₁ : (I.prod J).Local L (fun q => q.1.1) := fun _ _ _ e => e.1.1
  have h₂ : (I.prod J).Local L (fun q => q.2.1) := fun _ _ _ e => e.2.1
  refine p.mono_kernel (h.pure.mul (Layout.pure_eq h₁ h₂)) ?_ ?_
  · rintro ⟨⟨u,i⟩,v,j⟩
    by_cases hu : u = v <;> simp [hu,hi]
  rintro ⟨u,j⟩
  change s u j = _
  rw [← hs,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp [Function.uncurry,mul_comm]

end
end Erdos366.Affine
