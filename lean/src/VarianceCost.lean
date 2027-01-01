import VarianceFloor
import CrossRemaining

/-! The precise response of dispersion to its discriminant coefficient.
The other signed terms live in the zero-coefficient value. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
variable [IsGalois ℚ K] {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

theorem gap_difference (D : Inputs x y P S L n) (e h : ℝ) :
    dispersion D.build.data e h - dispersion D.build.data e 0 =
      (h/2) * ∑ i, squareGap D i := by
  have hen (z : Profile (Aut K)) :
      energy D.build.data e h z - energy D.build.data e 0 z = (h/2) * R2 z := by
    unfold energy
    ring
  unfold dispersion
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sub_sub_sub_comm,hen]
  unfold leafCost
  rw [← sum_sub_distrib]
  have hleaf : ∀ l, energy D.build.data e h (leaf D.build.data i l) / D.build.data.share l -
      energy D.build.data e 0 (leaf D.build.data i l) / D.build.data.share l =
      h/2 * (R2 (indicator D.marked i l) / ((2:ℝ)^D.depth l)⁻¹) := by
    intro l
    rw [← sub_div,hen,mul_div_assoc]
    rfl
  simp_rw [hleaf]
  rw [← mul_sum,← mul_sub]
  rfl

theorem dispersion_slope (x y c d : K) (n J : ℕ) (d₀ : Listing (Aut K))
    (e : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    let A := construct x y c d n J d₀
    ∀ (D : Inputs x y (Coord n A.S) A.S L n), D.mesh = grid → counts D.marked = A.raw →
    19/1500 * h * cubic K n ≤
      dispersion D.build.data e h - dispersion D.build.data e 0 := by
  intro A D hm hq
  rw [gap_difference]
  calc
    _ = (h/2) * (19/750 * cubic K n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (total_floor x y c d n J d₀ D hm hq) (by positivity)

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms gap_difference
#print axioms dispersion_slope
