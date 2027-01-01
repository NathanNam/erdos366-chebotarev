import SK846End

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


open Finset Matrix Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
variable {C : Type} [Fintype C] [DecidableEq C] {F : C → Type}
    [∀ i, Fintype (F i)]
variable [∀ i, DecidableEq (F i)] {I : Type} (b : ∀ i, Link I (F i))

theorem inverse847 (M : ∀ i, Matrix (F i) (F i) ℂ) (h : ∀ i, IsUnit (M i)) :
    (blockDiagonal' M)⁻¹ = blockDiagonal' (fun i => (M i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← blockDiagonal'_mul]
  have he : (fun i => M i * (M i)⁻¹) = (1 : ∀ i, Matrix (F i) (F i) ℂ) :=
    funext fun i => Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (h i))
  rw [he,blockDiagonal'_one]

theorem globalU847 :
    blockDiagonal' (fun i => (b i).G) =
      (blockDiagonal' (fun i => (b i).U))ᴴ⁻¹ * (blockDiagonal' (fun i => (b i).U))⁻¹ := by
  have hu (i) := (Erdos366.Change.normalize (b i).gp (b i).gu).1
  rw [blockDiagonal'_conjTranspose,
    inverse847 _ (fun i => (isUnit_conjTranspose _).mpr (hu i)),inverse847 _ hu,
    ← blockDiagonal'_mul]
  exact congrArg blockDiagonal' (funext fun i => (b i).gu)

theorem globalL847 :
    blockDiagonal' (fun i => (b i).G) - (blockDiagonal' (fun i => (b i).K))ᴴ *
      ((blockDiagonal' (fun i => (b i).G)).map star)⁻¹ * blockDiagonal' (fun i => (b i).K) =
    blockDiagonal' (fun i => (b i).G - (b i).Kᴴ * ((b i).G.map star)⁻¹ * (b i).K) := by
  have hg (i) : IsUnit ((b i).G.map star) := by
    rw [← conjTranspose_transpose (b i).G,(b i).gp.isHermitian.eq]
    exact (isUnit_transpose _).mpr (b i).gp.isStrictlyPositive.isUnit
  rw [blockDiagonal'_conjTranspose,blockDiagonal'_map _ _ (star_zero ℂ),
    inverse847 _ hg,← blockDiagonal'_mul,← blockDiagonal'_mul,← blockDiagonal'_sub]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inverse847
#print axioms Erdos366.Skeleton.Neutral.globalU847
#print axioms Erdos366.Skeleton.Neutral.globalL847
