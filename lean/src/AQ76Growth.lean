import AQ76Reduce

namespace Erdos366.CascadeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Bound (Y : ℝ) (x : Vec ι) := ∀ j, ((x j).natAbs : ℝ) ≤ Real.exp Y

def basis (i : ι) : Vec ι := Pi.single i 1

theorem basis_sum (x : Vec ι) : ∑ i, x i • basis i = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ e
    simp [basis,Pi.single_eq_of_ne (Ne.symm e)]
  · simp

def rowMass (F : Law ι) (j : ι) : ℝ :=
  ∑ l, ∑ k, ((F (basis l) (basis k) j).natAbs : ℝ)

theorem expanded (F : Law ι) (x y : Vec ι) (j : ι) :
    F x y j = ∑ l, ∑ k, x l * (y k * F (basis l) (basis k) j) := by
  have s : F x y = ∑ l, x l • F (basis l) y := by
    change F.flip y x = _
    conv_lhs => rw [← basis_sum x, map_sum]
    simp only [map_zsmul]
    rfl
  rw [s, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  have u : F (basis l) y = ∑ k, y k • F (basis l) (basis k) := by
    conv_lhs => rw [← basis_sum y, map_sum]
    simp only [map_zsmul]
  rw [u,Pi.smul_apply,Finset.sum_apply,zsmul_eq_mul,Finset.mul_sum]
  simp [Pi.smul_apply]

omit [DecidableEq ι] in
theorem natabs_sum (u : ι → ℤ) :
    ((∑ i, u i).natAbs : ℝ) ≤ ∑ i, ((u i).natAbs : ℝ) := by
  exact_mod_cast Int.natAbs_sum_le Finset.univ u

end
end Erdos366.CascadeGate
