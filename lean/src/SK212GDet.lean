import SK186Read
import SK159LogVolume
import SK187Level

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


open Finset

omit [IsGalois ℚ E] in
/-- An arbitrary nonsingular integral matrix contributes an embedding sum
of its determinant in addition to the log scales. Keep the column
permutation explicit so the very same unit can be used at every place. -/
theorem gammaDet212 {C : Type} [Fintype C] {N : ℕ}
    (M : Matrix (Fin N) C (𝓞 E)) (e : Fin N ≃ C) (hm : (M.submatrix id e).det ≠ 0)
    (s : C → ℝ) (hs : ∀ c, 0 < s c) :
    (∑ j, gamma M s (· < ·) j) =
      (∑ σ : E →ₐ[ℚ] ℂ, Real.log ‖σ (((M.submatrix id e).det : 𝓞 E) : E)‖) +
        (Module.finrank ℚ E:ℝ) * ∑ c, Real.log (s c) := by
  have hc (z : ℝ) : (∑ _σ : E →ₐ[ℚ] ℂ, z) = (Module.finrank ℚ E : ℝ) * z := by
    rw [sum_const,card_univ,AlgHom.card,nsmul_eq_mul]
  unfold gamma
  rw [sum_comm, ← hc, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  let r := arr186 M s σ
  let θ := σ.toRingHom.comp (algebraMap (𝓞 E) E)
  have he : (Matrix.of fun i j => r i (e j)) =
      θ.mapMatrix (M.submatrix id e) * Matrix.diagonal (fun j => (s (e j) : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rfl
  have hk : (Matrix.of fun i j => r i (e j)).det =
      σ (((M.submatrix id e).det : 𝓞 E) : E) * ∏ j, (s (e j) : ℂ) := by
    rw [he, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
    rfl
  have hd : σ (((M.submatrix id e).det : 𝓞 E) : E) ≠ 0 := by
    exact (map_ne_zero_iff σ σ.injective).mpr ((map_ne_zero_iff (algebraMap (𝓞 E) E)
      (IsFractionRing.injective (𝓞 E) E)).mpr hm)
  have hp : (∏ j, (s (e j) : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => Complex.ofReal_ne_zero.mpr (hs _).ne'
  have hn : (Matrix.of fun i j => r i (e j)).det ≠ 0 := by
    rw [hk]
    exact mul_ne_zero hd hp
  refine (logVolume r e hn).trans ?_
  rw [hk, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hd) (norm_ne_zero_iff.mpr hp)]
  congr 1
  rw [norm_prod, Real.log_prod (fun j _ => norm_ne_zero_iff.mpr
    (Complex.ofReal_ne_zero.mpr (hs (e j)).ne'))]
  apply Eq.trans _ (e.sum_comp (fun c => Real.log (s c)))
  exact sum_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs _)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gammaDet212
