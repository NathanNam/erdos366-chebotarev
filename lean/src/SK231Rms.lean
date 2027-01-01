import SK228End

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


open WindowPrice
open scoped BigOperators

omit [IsGalois ℚ E] in
/-- A common bound at all embeddings controls the marker of each
conjugate. The averaging is over the original assignment space. -/
theorem rms231 {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (I : Sector) (f : X → 𝓞 E) (hf : A.Typed I f) (g : Gal(E/ℚ))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x (σ : E →ₐ[ℚ] ℂ), ‖σ (f x : E)‖ ≤ Real.exp B) :
    (Win.marker (A := A) (K := E) I (fun w => RingOfIntegers.mapRingHom g.toRingHom (f w))
      (fun _ _ he => congrArg (RingOfIntegers.mapRingHom g.toRingHom) (hf he))).rms ≤ B + 1 := by
  let := Fintype.ofFinite X
  let M := 𝔼 φ : E →+* ℂ, 𝔼 x, ‖φ (g (f x : E))‖ ^ 2
  have hm : M ≤ Real.exp B ^ 2 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro φ _
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    exact pow_le_pow_left₀ (norm_nonneg _) (h x (φ.comp g.toRingHom).toRatAlgHom) 2
  have hm0 : 0 ≤ M := by
    apply Finset.expect_nonneg
    intro φ _
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _
  have h1 : ((1 : 𝓞 E) : E) = 1 := rfl
  simp only [Win.rms, Win.marker, Cut.full, ite_true, h1, div_one, mul_zero,
    Real.exp_zero, one_mul]
  change Real.log (1 + M) / 2 ≤ B + 1
  have hs : 1 ≤ Real.exp B ^ 2 := one_le_pow₀ (Real.one_le_exp_iff.mpr hB)
  have hl := Real.log_le_log (show 0 < 1 + M by positivity)
    (show 1 + M ≤ 2 * Real.exp B ^ 2 by linarith only [hm,hs])
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
    Nat.cast_ofNat] at hl
  linarith only [hl,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rms231
