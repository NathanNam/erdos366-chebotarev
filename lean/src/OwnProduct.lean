import OwnBase

/-! The selected embedding is an isometry of the coordinate modules.
Its projection onto V complements the unselected diagonal. -/
namespace Global366.SlotEnergy.Component.Splice.Own
open Matrix Chain Volume Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I : Type} [DecidableEq I] (K : Type) [Field K] (s : I → Prop)
variable [Fintype I]

theorem project : (P K s)ᵀ * P K s = 1 := by
  ext i j
  rw [Matrix.mul_apply,sum_eq_single_of_mem i.val (mem_univ _)]
  · simp [P,Matrix.one_apply,Subtype.ext_iff]
  · intro k _ hk
    simp [P,hk]

theorem complement : D K s + P K s * (P K s)ᵀ = 1 := by
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply]
  by_cases h : s i
  · rw [sum_eq_single_of_mem (⟨i,h⟩ : J s) (mem_univ _)]
    · by_cases hij : i = j
      · subst j
        simp [D,P,h]
      · simp [D,P,hij,Ne.symm hij]
    · intro k _ hk
      have hn : i ≠ k.val := fun he => hk (Subtype.ext he.symm)
      simp [P,hn]
  · have hz : ∀ k : J s, i ≠ k.val := fun k hk => h (hk.symm ▸ k.property)
    simp [P,hz,D,Matrix.diagonal_apply,Matrix.one_apply,h]

theorem product (up : Bool) :
    C K s up * U K s up =
      if up then Matrix.fromBlocks 1 (P K s) 0 1
      else Matrix.fromBlocks 1 0 (-(P K s)ᵀ) 1 := by
  cases up <;> simp [C,U,Matrix.fromBlocks_multiply,complement,project]

end
end Global366.SlotEnergy.Component.Splice.Own
open Global366.SlotEnergy.Component.Splice.Own
#print axioms project
#print axioms complement
#print axioms product
