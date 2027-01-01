import SK637End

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

variable {X C : Matrix ι ι ℂ} {z : ℂ}

theorem inside638 (hx : ‖X‖ < 1) (hz : ‖z‖ = 1) : ‖z^2 • X‖ < 1 := by
  rw [norm_smul,norm_pow,hz,one_pow,one_mul]
  exact hx

theorem resolvent638 (hx : ‖X‖ < 1) (hc : ‖C‖ < 1) (hz : ‖z‖ = 1) :
    (denom (z^2 • X) C)⁻¹ =
      1 + z^2 • (-(X*C) * (denom (z^2 • X) C)⁻¹) := by
  have hu : IsUnit (denom (z^2 • X) C) := j_unit (inside638 hx hz) hc
  have he := inv_right hu
  let R := (denom (z^2 • X) C)⁻¹
  change (1+(z^2 • X)*C)*R = 1 at he
  rw [add_mul,one_mul,smul_mul_assoc,smul_mul_assoc] at he
  change R = 1 + z^2 • (-(X*C) * R)
  rw [neg_mul,smul_neg,← sub_eq_add_neg]
  exact eq_sub_of_add_eq he

def block638 (X C : H) (j : ℕ) := C * (-(X*C))^j

def tail638 (X C : H) (W h : ι → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  let V := shift (z^2 • X) (z • W) h
  z^(2*j) * (V ⬝ᵥ (block638 X C j * (denom (z^2 • X) C)⁻¹) *ᵥ V)

def mode638 (X C : H) (W h : ι → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  let V := shift (z^2 • X) (z • W) h
  z^(2*j) * (V ⬝ᵥ block638 X C j *ᵥ V)

theorem step638 (hx : ‖X‖ < 1) (hc : ‖C‖ < 1) (hz : ‖z‖ = 1)
    (W h : ι → ℂ) (j : ℕ) :
    tail638 X C W h j z = mode638 X C W h j z + tail638 X C W h (j+1) z := by
  have hb : block638 X C (j+1) = block638 X C j * (-(X*C)) := by
    rw [block638,block638,pow_succ,Matrix.mul_assoc]
  let R := (denom (z^2 • X) C)⁻¹
  have he : block638 X C j * R =
      block638 X C j + z^2 • (block638 X C (j+1) * R) := by
    conv_lhs => rhs; rw [show R = _ from resolvent638 hx hc hz]
    rw [mul_add,mul_one,mul_smul_comm,hb,Matrix.mul_assoc]
  dsimp only [tail638,mode638]
  rw [he,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    Nat.mul_add,Nat.mul_one,pow_add]
  ring

theorem initial638 (X C : H) (W h : ι → ℂ) (z : ℂ) :
    increment C (z^2 • X) (z • W) h =
      (star h ⬝ᵥ (z • W + z • W + h + (z^2 • X) *ᵥ star h)) -
      tail638 X C W h 0 z := by
  simp only [Erdos366.Change.increment,tail638,block638,mul_zero,pow_zero,mul_one,one_mul]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inside638
#print axioms Erdos366.Skeleton.Neutral.resolvent638
#print axioms Erdos366.Skeleton.Neutral.block638
#print axioms Erdos366.Skeleton.Neutral.tail638
#print axioms Erdos366.Skeleton.Neutral.mode638
#print axioms Erdos366.Skeleton.Neutral.step638
#print axioms Erdos366.Skeleton.Neutral.initial638
