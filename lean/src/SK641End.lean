import SK638End
import Q58Rotate

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

open scoped MatrixOrder ComplexOrder
variable {X C : Matrix ι ι ℂ} {r : ℝ} {z : ℂ}

theorem one641 : ‖(1:H)‖ ≤ 1 :=
  (rotate_factors (L:=(1:H)) (by simp)).1

theorem product641 (hx : ‖X‖ < 1) (hc : ‖C‖ ≤ r) : ‖-(X*C)‖ ≤ r := by
  rw [norm_neg]
  exact (norm_mul_le X C).trans ((mul_le_of_le_one_left (norm_nonneg C) hx.le).trans hc)

theorem powers641 (hx : ‖X‖ < 1) (hc : ‖C‖ ≤ r) (k : ℕ) :
    ‖block638 X C k‖ ≤ r^(k+1) := by
  induction k with
  | zero => simpa [block638] using hc
  | succ k ih =>
    have hb : block638 X C (k+1) = block638 X C k * (-(X*C)) := by
      rw [block638,block638,pow_succ,Matrix.mul_assoc]
    rw [hb,pow_succ r (k+1)]
    exact (norm_mul_le _ _).trans (mul_le_mul ih (product641 hx hc) (norm_nonneg _)
      ((norm_nonneg _).trans ih))

theorem inverse641 (hx : ‖X‖ < 1) (hc : ‖C‖ ≤ r) (hr : r < 1) (hz : ‖z‖ = 1) :
    (1-r)*‖(denom (z^2 • X) C)⁻¹‖ ≤ 1 := by
  let R := (denom (z^2 • X) C)⁻¹
  have he : ‖R‖ ≤ ‖(1:H)‖ + ‖z^2 • (-(X*C)*R)‖ :=
    (congrArg norm (resolvent638 hx (hc.trans_lt hr) hz)).trans_le (norm_add_le _ _)
  rw [norm_smul,norm_pow,hz,one_pow,one_mul] at he
  have hh := (norm_mul_le (-(X*C)) R).trans
    (mul_le_mul_of_nonneg_right (product641 hx hc) (norm_nonneg R))
  change (1-r)*‖R‖ ≤ 1
  linarith only [he,hh,one641 (ι:=ι)]

theorem rotation641 (xs : X.IsSymm) (hx : ‖X‖ < 1) (hz : ‖z‖ = 1) (W : ι → ℂ) :
    (z^2 • X).IsSymm ∧ Q (z^2 • X) (z • W) = Q X W := by
  have he : star z * z = 1 := by
    rw [Complex.star_def,Complex.conj_mul',hz]
    norm_num
  have hu : (z • (1:H))ᴴ * (z • (1:H)) = 1 := by
    rw [conjTranspose_smul,conjTranspose_one,smul_mul_assoc,one_mul,smul_smul,he,one_smul]
  have hh := Erdos366.Change.rotate xs hx hu W
  rw [transpose_smul,transpose_one,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
      smul_smul,← sq,smul_mulVec,one_mulVec] at hh
  exact ⟨hh.1,hh.2.2⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.one641
#print axioms Erdos366.Skeleton.Neutral.product641
#print axioms Erdos366.Skeleton.Neutral.powers641
#print axioms Erdos366.Skeleton.Neutral.inverse641
#print axioms Erdos366.Skeleton.Neutral.rotation641
