import OrthoMix
import OrthoFactor
import OrthoPrice

/-! Change only the initial symmetric rows of the actual matrix. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset
variable (A : Net K Z n)

def startRows (A : Net K Z n) : Net K Z n where
  S := A.S
  fin := A.fin
  dec := A.dec
  X := liftBasis A.S (shift n (-(1/2:K))) * A.X
  r := A.r
  src := A.src
  dst := A.dst

variable {A}
theorem start_valid (h : A.Valid p cl x y c d w) :
    (startRows A).Valid p cl x y c d w := by
  refine ⟨h.1,fun z σ => ?_⟩
  obtain ⟨D⟩ := h.2 z σ
  have G := left_mix D (fun i j => rfl) _ _ (shift_cancel n (-(1/2:K))) (shift_ok _ σ _)
  rw [← Matrix.mul_assoc] at G
  exact ⟨G⟩

omit [NumberField K] in
theorem initial_entry (h : A.Corner) (i j : Fin (n+1)) :
    (startRows A).X (.inl i) (.inl j) = shift n (-(1/2:K)) i j := by
  change (liftBasis A.S (shift n (-(1/2:K))) * A.X) (.inl i) (.inl j) = _
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  unfold Net.Corner at h
  simp [liftBasis,h]

omit [NumberField K] in
theorem scalar_entry_fixed (A : Net K Z n) (i : A.S) (j : Coord n A.S) :
    (startRows A).X (.inr i) j = A.X (.inr i) j := by
  change (liftBasis A.S (shift n (-(1/2:K))) * A.X) (.inr i) j = _
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [liftBasis,Matrix.one_apply]

def limitRows (A : Net K Z n) (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ) :
    Matrix (Coord n A.S) (Coord n A.S) ℂ :=
  scaled (Real.log hexScale) (startRows A).X τ (r (InfinitePlace.mk τ.toRingHom))

theorem initial_correct (h : A.Corner) (r : InfinitePlace K → A.S → ℝ)
    (τ : K →ₐ[ℚ] ℂ) (i j : Fin (n+1)) :
    limitRows A r τ (.inl i) (.inl j) =
      (Real.exp (-gs n 0 i.val) : ℂ) * hexInv n i j := by
  have hi := congrArg (fun M => M i j) (shift_map n τ.toRingHom (-(1/2:K)))
  simp only [Matrix.map_apply,map_neg,map_div₀,map_one,map_ofNat] at hi
  simp only [limitRows,scaled,Matrix.of_apply,coordsPrice,extras,Sum.elim_inl,
    Real.exp_zero,Complex.ofReal_one,mul_one]
  erw [initial_entry h i j]
  exact (congrArg (fun z => (Real.exp (-gs n (Real.log hexScale) i.val) : ℂ) * z) hi).trans
    (recombine i j)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms start_valid
#print axioms initial_correct
