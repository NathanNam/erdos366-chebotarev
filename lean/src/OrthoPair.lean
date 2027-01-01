import OrthoBoundTotal

/-! In the normalized corner the coefficients of any symmetric output
are exactly the coordinates used in the row budget. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset
variable {S : Type} (Y : Matrix (Coord n S) (Coord n S) ℂ)
def Standard (Y : Matrix (Coord n S) (Coord n S) ℂ) : Prop :=
  ∀ i j : Fin (n+1), Y (.inl i) (.inl j) = (Real.exp (-gs n 0 i.val) : ℂ) * hexInv n i j

theorem sqroot (S : Type) (i : Fin (n+1)) :
    Real.sqrt (coordWeight (.inl i : Coord n S)) = Real.exp (-gs n 0 i.val) := by
  change Real.sqrt (n.choose i.val : ℝ) = _
  rw [← exp_square i,Real.sqrt_sq (norm_nonneg _),Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem coordinates (h : Standard Y) (s : S) (l : Fin (n+1)) :
    (∑ i : Fin (n+1), normalizedRow Y s i * Y (.inl i) (.inl l)) = Y (.inr s) (.inl l) := by
  let H := powerMatrix n (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1)
  have hinv : H * hexInv n = 1 := mul_eq_one_comm.mp (hex_inverse n)
  have h₁ (i : Fin (n+1)) :
      normalizedRow Y s i * Y (.inl i) (.inl l) =
        (∑ j : Fin (n+1), Y (.inr s) (.inl j) * H j i) * hexInv n i l := by
    rw [normalizedRow,sqroot,h i l,← mul_assoc,div_mul_cancel₀]
    · rfl
    · exact_mod_cast (Real.exp_pos _).ne'
  simp_rw [h₁,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,← Matrix.mul_apply,hinv]
  simp [Matrix.one_apply]

theorem contraction (h : Standard Y) (s t : S) (u : Fin (n+1) → ℂ)
    (hv : ∀ i, Y (.inl i) (.inr t) = ∑ l : Fin (n+1), Y (.inl i) (.inl l) * u l) :
    pairing Y s t = ∑ l : Fin (n+1), Y (.inr s) (.inl l) * u l := by
  unfold pairing
  simp_rw [hv,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul,coordinates Y h]

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms coordinates
#print axioms contraction
