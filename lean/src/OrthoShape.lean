import OrthoLink
import OrthoPair
import OrthoLimit

/-! The scalar-scalar estimate follows automatically from the two
cross-block bounds, even if the schedule has arbitrarily many stages. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset Net

variable {A : Net K Z n}

theorem scalar_exact (A : Net K Z n) (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ)
    (s t : A.S) :
    limitRows A r τ (.inr s) (.inr t) =
      (Real.exp (-r (InfinitePlace.mk τ.toRingHom) s) : ℂ) * τ (A.X (.inr s) (.inr t)) *
      (Real.exp (r (InfinitePlace.mk τ.toRingHom) t) : ℂ) := by
  simp only [limitRows,scaled,Matrix.of_apply,extras,coordsPrice,Sum.elim_inr]
  erw [scalar_entry_fixed A s (.inr t)]

theorem shape (hc : A.Corner) (hp : Paths A.X)
    (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ) :
    ScalarShape (limitRows A r τ) := by
  intro s t
  rcases hp s t with h | ⟨rfl,h⟩ | h
  · left
    rw [scalar_exact,h,map_zero,mul_zero,zero_mul]
  · right
    left
    rw [scalar_exact,h,map_one,mul_one,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,Complex.ofReal_one]
  · right
    right
    left
    rw [contraction _ (initial_correct hc r τ) s t _ (column hc r τ t)]
    apply line
    erw [scalar_entry_fixed A s (.inr t),h]
    apply sum_congr rfl
    intro l _
    erw [scalar_entry_fixed A s (.inl l)]

theorem whole_bound (hc : A.Corner) (hp : Paths A.X)
    (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ)
    (cv : ColumnBudget (limitRows A r τ)) (rv : RowBudget (limitRows A r τ)) :
    Inputs.idealHS2 (fun ρ i j => limitRows A r ρ i j) τ ≤
      (n:ℝ) + ((Fintype.card A.S:ℝ)+1)^2 :=
  paired_idealHS2_le (limitRows A r) τ (initial_correct hc r τ) cv rv (shape hc hp r τ)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms shape
#print axioms whole_bound
