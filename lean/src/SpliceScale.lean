import SpliceAdjust
import SpliceLedger

/-! Scale the input rows and only the scalar output columns of X.
The remaining column factors come from the prescribed metric. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open GainLink Finset

def extras {S : Type} (n : ℕ) (r : S → ℝ) : Coord n S → ℝ :=
  Sum.elim (fun _ => 0) r

variable {S : Type} [Fintype S]

def rescale (X : Matrix (Coord n S) (Coord n S) K) (τ : K →ₐ[ℚ] ℂ) (r : S → ℝ) :=
  Matrix.of fun i j => (Real.exp (-coordsPrice n r 0 i) : ℂ) *
    τ (X i j) * (Real.exp (extras n r j) : ℂ)

def observer (Y : Matrix (Coord n S) (Coord n S) ℂ) (x y c d : K) (g : Aut K)
    (τ : K →ₐ[ℚ] ℂ) :=
  Matrix.of fun i j => (∑ l, Y i l * τ (monomials S n d (-y) (-c) x g l j)) *
    (Real.exp (tariff S n (archLog (g.symm x) (g.symm y) τ) j) : ℂ)

theorem rescale_entry (X : Matrix (Coord n S) (Coord n S) K) (r : S → ℝ)
    (x y c d : K) (g : Aut K) (τ : K →ₐ[ℚ] ℂ) (i j : Coord n S) :
    observer (rescale X τ r) x y c d g τ i j =
    (Real.exp (-coordsPrice n r 0 i) : ℂ) * τ (reading X x y c d g i j) *
      (Real.exp (coordsPrice n r (archLog (g.symm x) (g.symm y) τ) j) : ℂ) := by
  let R := monomials S n d (-y) (-c) x g
  have diag (l : Coord n S) : (Real.exp (extras n r l) : ℂ) * τ (R l j) =
      (Real.exp (extras n r j) : ℂ) * τ (R l j) := by
    by_cases ht : block l = block j
    · have he : extras n r l = extras n r j := by
        cases l <;> cases j <;> simp_all [extras,block]
      rw [he]
    · rw [show R l j = 0 from mono_other g l j ht,map_zero,mul_zero,mul_zero]
  have split : coordsPrice n r (archLog (g.symm x) (g.symm y) τ) j =
      extras n r j + tariff S n (archLog (g.symm x) (g.symm y) τ) j := by
    cases j <;> simp [extras,tariff,coordsPrice]
  rw [split,Real.exp_add,Complex.ofReal_mul]
  change (∑ l, rescale X τ r i l * τ (R l j)) * _ =
    _ * τ ((X * R) i j) * _
  rw [Matrix.mul_apply,map_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul,rescale,Matrix.of_apply,mul_assoc _ (Real.exp (extras n r l) : ℂ),diag]
  ring

theorem active_sum {I : Type} [Fintype I] (q : I → ℕ) (r : I → ℝ) (k : ℕ) :
    (∑ i : Active q k, r i.val) = subtotal q r k := by
  rw [← Finset.sum_subtype (univ.filter (fun i => k ≤ q i)) (by simp) r,sum_filter]
  rfl

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms rescale_entry
