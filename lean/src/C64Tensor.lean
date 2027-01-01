import C64Basis
import C64Product

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
variable {n : ℕ} (E : Type) [Field E] [NumberField E]

omit [Z.WindowLaws] in
theorem tensor_measure (P : BProbe Z.series I (T Z n)) :
    (overBlock Z E P).cap 0 = Fintype.card (Over.Ix E) • P.raw.cap 0 :=
  pi_measure P (fun _ => Over.equiv)

omit [Z.WindowLaws] in
theorem literal_measure (P : BProbe Z.series I (T Z n)) :
    ((overBlock Z E P).pull 0 (overLit Z E n)).cap 0 =
      Fintype.card (Over.Ix E) • (P.raw.pull 0 (literal Z n)).cap 0 := by
  rw [coord]
  exact pi_measure (P.pull (literal Z n)) (fun _ => ModO.equiv (Over.basis E) (p^n))

variable {k m : ℕ} {s : Set ℝ} {x : ℝ}
variable {Z} (B : Frame Z (k+1) m s)

theorem tensor_saturation (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime (k+1) m))
    (hi : Inside p s) :
    ((overBlock Z E (block B I h)).pull 0 (overLit Z E (k+1))).cap 0 =
    (overBlock Z E (block B I h)).cap 0 := by
  rw [literal_measure,tensor_measure,literal_block B I h hi]

omit [Z.WindowLaws] in
theorem density_ne (I : Sector) (h : 0 < width s) :
    BProbe.scale Z.U I (width s) ≠ 0 := by
  rw [← map_zero (BProbe.scale Z.U I)]
  exact fun e => h.ne' (BProbe.scale_inj Z.U I e)

end
end Erdos366.Columns
