import SK1395End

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


open Matrix Finset Real Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 6400000
set_option maxRecDepth 50000
variable {I D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
    (w : Link I D) {s : ℝ} (hs : 0 < s)

theorem inverse1396 (M : Matrix D D ℂ) (x : ℂ) (hx : x ≠ 0) :
    (x • M)⁻¹ = x⁻¹ • M⁻¹ := by
  by_cases h : IsUnit M.det
  · let := invertibleOfNonzero hx
    rw [Matrix.inv_smul M x h, invOf_eq_inv]
  · have h' : ¬ IsUnit (x • M).det := by
      rw [det_smul]
      exact fun e => h (isUnit_of_mul_isUnit_right e)
    rw [nonsing_inv_apply_not_isUnit _ h',nonsing_inv_apply_not_isUnit _ h,smul_zero]

include hs in
theorem schur1396 :
    (s : ℂ) • w.G - ((s : ℂ) • w.K)ᴴ * (((s : ℂ) • w.G).map star)⁻¹ * ((s : ℂ) • w.K) =
      (s : ℂ) • (w.G - w.Kᴴ * (w.G.map star)⁻¹ * w.K) := by
  have hm : ((s : ℂ) • w.G).map star = (s : ℂ) • w.G.map star := by
    ext i k
    simp
  have hz : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [hm,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    inverse1396 _ _ hz,Matrix.smul_mul, Matrix.mul_smul w.Kᴴ,
    smul_smul,mul_inv_cancel₀ hz,one_smul,Matrix.mul_smul,smul_sub]

def rescale1396 : Link I D where
  e := w.e
  l := w.l
  U := ((√s : ℂ)⁻¹) • w.U
  L := (√s : ℂ) • w.L
  G := (s : ℂ) • w.G
  K := (s : ℂ) • w.K
  gp := w.gp.smul (Complex.zero_lt_real.mpr hs)
  ks := w.ks.smul _
  pd := by
    rw [schur1396 w hs]
    exact w.pd.smul (Complex.zero_lt_real.mpr hs)
  gu := by
    have hp : (√s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
    have he : (√s : ℂ) * (√s : ℂ) = (s : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hs.le
    rw [conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
      inverse1396 _ _ (inv_ne_zero hp),inverse1396 _ _ (inv_ne_zero hp),
      inv_inv,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,w.gu]
  gl := by
    have he : (√s : ℂ) * (√s : ℂ) = (s : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hs.le
    rw [schur1396 w hs,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul,smul_smul,he,w.gl]
    rfl
  hi := w.hi
  hu := by
    intro i k h
    exact w.hu i k fun hz => h (by simp [hz])


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inverse1396
#print axioms Erdos366.Skeleton.Neutral.schur1396
#print axioms Erdos366.Skeleton.Neutral.rescale1396
