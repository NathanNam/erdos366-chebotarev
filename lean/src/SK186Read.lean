import SK186Estimate

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset Matrix

def arr186 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ) (σ : E →ₐ[ℚ] ℂ)
    (i : Fin N) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun j => σ (M i j : E) * (s j : ℂ))

omit [Fintype A] in
theorem coord186 (v : Fin N → EuclideanSpace ℂ A) (c : Fin N → ℂ) (a : A) :
    (∑ i, c i • v i) a = ∑ i, c i * v i a := by
  change EuclideanSpace.projₗ a (∑ i, c i • v i) = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => rfl

theorem space186 (u : EuclideanSpace ℂ A) {Z : ℝ} (hz : 0 ≤ Z)
    (h : ∀ j, ‖u j‖ ≤ Z) : ‖u‖ ≤ Fintype.card A * Z := by
  have hc : (Fintype.card A:ℝ) ≤ (Fintype.card A:ℝ)^2 := by
    exact_mod_cast (show Fintype.card A ≤ (Fintype.card A)^2 by nlinarith)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.norm_sq_eq,mul_pow]
  exact (show (∑ a, ‖u a‖ ^ 2) ≤ (Fintype.card A:ℝ) * Z^2 from by
    simpa using sum_le_sum (s := univ) fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

theorem detLower186 {Z : ℝ} (hz : 1 ≤ Z) (z : 𝓞 E) (hn : z ≠ 0)
    (h : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (z : E)‖ ≤ Z) (σ : E →ₐ[ℚ] ℂ) :
    1 ≤ ‖σ (z:E)‖ * Z^Fintype.card (E →ₐ[ℚ] ℂ) := by
  have h₀ := zero_le_one.trans hz
  have hp := normProd186 z hn
  rw [← Finset.mul_prod_erase _ _ (mem_univ σ)] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun τ _ => h τ)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ hz (card_le_univ _)

def power186 (m d : ℕ) := (m+1)*(d+1)+1

theorem readBound186 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ) (e : Fin N ≃ A)
    (hb : Function.Bijective M.mulVec) {Z : ℝ} (hz : 1 ≤ Z)
    (hZ : (Fintype.card (Equiv.Perm (Fin N)):ℝ) ≤ Z)
    (hw : boundedEntries M Z) (hs : ∀ j, 1 ≤ |s j| * Z)
    (σ : E →ₐ[ℚ] ℂ) (c : Fin N → ℂ) (i : Fin N) :
    ‖c i‖ ≤ Z ^ power186 N (Fintype.card (E →ₐ[ℚ] ℂ)) * ‖∑ j, c j • arr186 M s σ j‖ := by
  let z := (M.submatrix id e).det
  let D (τ : E →ₐ[ℚ] ℂ) := Matrix.of fun i j => τ (M i (e j) : E)
  have hd (τ : E →ₐ[ℚ] ℂ) : (D τ).det = τ (z:E) := by
    let ρ := τ.toRingHom.comp (algebraMap (𝓞 E) E)
    exact (RingHom.map_det ρ (M.submatrix id e)).symm
  have hd' (τ : E →ₐ[ℚ] ℂ) : ‖τ (z:E)‖ ≤ Z^(N+1) := by
    rw [← hd]
    exact detNorm186 hZ _ fun i j => hw i (e j) τ
  have hl := detLower186 (one_le_pow₀ hz) z (detNonzero186 M e hb) hd' σ
  rw [← hd] at hl
  let v := ∑ j, c j • arr186 M s σ j
  have h₀ := zero_le_one.trans hz
  have hu (j : Fin N) : ‖∑ i, c i * D σ i j‖ ≤ Z * ‖v‖ := by
    let u := ∑ i, c i * D σ i j
    have he : v (e j) = u * (s (e j) : ℂ) := by
      simp only [v,coord186,arr186,u,D,of_apply,Finset.sum_mul,mul_assoc]
    have ha := PiLp.norm_apply_le v (e j)
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs] at ha
    calc
      ‖u‖ ≤ ‖u‖ * (|s (e j)| * Z) := le_mul_of_one_le_right (norm_nonneg _) (hs _)
      _ = Z * (‖u‖ * |s (e j)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha h₀
  let d := Fintype.card (E →ₐ[ℚ] ℂ)
  have hh := detRead186 hz hZ (D σ) (fun i j => hw i (e j) σ) c _ (mul_nonneg h₀ (norm_nonneg v)) hu i
  calc
    _ ≤ ‖c i‖ * (‖(D σ).det‖ * (Z^(N+1))^d) := le_mul_of_one_le_right (norm_nonneg _) hl
    _ = ‖c i‖ * ‖(D σ).det‖ * (Z^(N+1))^d := (mul_assoc ..).symm
    _ ≤ Z^(N+1) * (Z * ‖v‖) * (Z^(N+1))^d :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = Z ^ power186 N d * ‖v‖ := by
      rw [power186,pow_succ Z ((N+1)*(d+1)),pow_mul,pow_succ _ d]
      ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arr186
#print axioms Erdos366.Skeleton.Neutral.coord186
#print axioms Erdos366.Skeleton.Neutral.space186
#print axioms Erdos366.Skeleton.Neutral.detLower186
#print axioms Erdos366.Skeleton.Neutral.power186
#print axioms Erdos366.Skeleton.Neutral.readBound186
