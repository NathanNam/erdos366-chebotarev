import OwnProduct
import OwnSupport
import OwnTri

/-! Every matched active submatrix of the coefficient change is
triangular with diagonal signs, in a linear order refining block rank. -/
namespace Global366.SlotEnergy.Component.Splice.Own
open Matrix Chain Volume Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000


theorem rank_upper {A : Type} [Fintype A] (M : Matrix A A ℂ) (r : A → ℕ)
    (hz : ∀ i j, i ≠ j → r j ≤ r i → M i j = 0)
    (hu : ∀ i, ‖M i i‖ = 1) : Built M := by
  let t : A → ℕ ×ₗ Fin (Fintype.card A) := fun i => toLex (r i,Fintype.equivFin A i)
  have ht : Function.Injective t := by
    intro i j he
    exact (Fintype.equivFin A).injective (congrArg (fun z => (ofLex z).2) he)
  let _ : LinearOrder A := LinearOrder.lift' t ht
  apply Built.upper _ _ hu
  intro i j hij
  exact hz i j hij.ne' (Prod.Lex.monotone_fst (t j) (t i) hij.le)

variable {K I : Type} [Field K] [DecidableEq I] [Fintype I]
theorem built (σ : K →+* ℂ) (s : I → Prop) (up : Bool) (out : Both s → ℕ) (k : ℕ) :
    Built ((Chain.cut (C K s up) out k (swap s)).map σ) := by
  apply rank_upper _ (fun i => Own.rank s up i.val)
  · intro i j hne hle
    have hij : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    rw [Matrix.map_apply,Chain.cut,Matrix.submatrix_apply,zero_off K s up _ _ hij hle,map_zero]
  · intro i
    rw [Matrix.map_apply,Chain.cut,Matrix.submatrix_apply,Own.sign]
    rcases i with ⟨x|y,_⟩ <;> simp

end
end Global366.SlotEnergy.Component.Splice.Own
open Global366.SlotEnergy.Component.Splice.Own
#print axioms rank_upper
#print axioms built
