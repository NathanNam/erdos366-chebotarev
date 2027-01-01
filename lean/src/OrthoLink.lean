import OrthoStart
import OrthoProduct

/-! The column of the initial rows addressed to t is the image of a
single vector. The same vector controls every contracted entry to t. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset
variable {A : Net K Z n}

omit [NumberField K] in
theorem column_before (A : Net K Z n) (i : Fin (n+1)) (t : A.S) :
    (startRows A).X (.inl i) (.inr t) =
      ∑ l : Fin (n+1), shift n (-(1/2:K)) i l * A.X (.inl l) (.inr t) := by
  change (liftBasis A.S (shift n (-(1/2:K))) * A.X) (.inl i) (.inr t) = _
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [liftBasis]

def vector (A : Net K Z n) (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ)
    (t : A.S) (l : Fin (n+1)) : ℂ :=
  τ (A.X (.inl l) (.inr t)) * Real.exp (r (InfinitePlace.mk τ.toRingHom) t)

theorem line (A : Net K Z n) (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ)
    (t : A.S) (i : Coord n A.S)
    (h : (startRows A).X i (.inr t) =
      ∑ l : Fin (n+1), (startRows A).X i (.inl l) * A.X (.inl l) (.inr t)) :
    limitRows A r τ i (.inr t) =
      ∑ l : Fin (n+1), limitRows A r τ i (.inl l) * vector A r τ t l := by
  simp only [limitRows,scaled,Matrix.of_apply,extras,Sum.elim_inl,Sum.elim_inr,vector,
    Real.exp_zero,Complex.ofReal_one,mul_one]
  erw [h,map_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro l _
  rw [map_mul]
  simp only [mul_assoc]
  rfl

theorem column (h : A.Corner) (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ)
    (t : A.S) (i : Fin (n+1)) :
    limitRows A r τ (.inl i) (.inr t) =
      ∑ l : Fin (n+1), limitRows A r τ (.inl i) (.inl l) * vector A r τ t l := by
  apply line
  erw [column_before A i t]
  apply sum_congr rfl
  intro l _
  erw [initial_entry h]

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms column
