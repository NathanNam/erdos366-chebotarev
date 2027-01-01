import SK242End
import SK186Gamma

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


variable {C Y : Type} [Fintype C] [Fintype Y] (e : C ⊕ C ≃ Y)
open Finset

theorem spanDistance1496 (p : EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ Y)
    {L : ℝ} (hL : 0 < L) (hp : ∀ v, ‖p v‖ ≤ L * ‖v‖)
    {v : EuclideanSpace ℂ C} {w : EuclideanSpace ℂ Y}
    {A : Set (EuclideanSpace ℂ C)} {B : Set (EuclideanSpace ℂ Y)}
    (he : p v = w) (h : ∀ z ∈ A, p z ∈ Submodule.span ℂ B) :
    Metric.infDist w (Submodule.span ℂ B : Set (EuclideanSpace ℂ Y)) ≤
      L * Metric.infDist v (Submodule.span ℂ A : Set (EuclideanSpace ℂ C)) := by
  have hl : Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap p :=
    Submodule.span_le.mpr fun z hz => h z hz
  rw [← div_le_iff₀' hL]
  refine (Metric.le_infDist ⟨0, (Submodule.span ℂ A).zero_mem⟩).mpr ?_
  intro z hz
  have hz' : p z ∈ (Submodule.span ℂ B : Set (EuclideanSpace ℂ Y)) := hl hz
  rw [div_le_iff₀' hL]
  refine (Metric.infDist_le_dist_of_mem hz').trans ?_
  rw [← he, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hp _

def duplicate1496 (r : C → ℝ) : EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ Y where
  toFun v := WithLp.toLp 2 (fun y => Sum.elim (fun c => v c)
    (fun c => (r c : ℂ) * v c) (e.symm y))
  map_add' v w := by
    apply PiLp.ext
    intro y
    obtain ⟨c | c, rfl⟩ := e.surjective y <;> simp [mul_add]
  map_smul' a v := by
    apply PiLp.ext
    intro y
    obtain ⟨c | c, rfl⟩ := e.surjective y <;> simp [mul_left_comm]

theorem duplicateNorm1496 {r : C → ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hr : ∀ c, |r c| ≤ u) (v : EuclideanSpace ℂ C) :
    ‖duplicate1496 e r v‖ ≤ (1 + u) * ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,
    ← e.sum_comp (fun y => ‖duplicate1496 e r v y‖ ^ 2),Fintype.sum_sum_type]
  simp [duplicate1496,mul_pow]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hs : 0 ≤ ∑ c, ‖v c‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow, Real.sq_sqrt hs]
  have hb : (∑ c, |r c| ^ 2 * ‖v c‖ ^ 2) ≤ u^2 * ∑ c, ‖v c‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hr c) 2) (sq_nonneg _)
  simp only [sq_abs] at hb
  nlinarith only [hb,mul_nonneg hu hs]

theorem logTight1496 {a b u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (h₁ : a ≤ b) (h₂ : b ≤ (1+u) * a) :
    |Real.log b - Real.log a| ≤ Real.log (1+u) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [mul_zero] at h₂
    rw [le_antisymm h₂ h₁,sub_self,abs_zero]
    exact Real.log_nonneg (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h h₁)),sub_le_iff_le_add,
    ← Real.log_mul (by positivity : 1+u ≠ 0) h.ne']
  exact Real.log_le_log (h.trans_le h₁) h₂

omit [IsGalois ℚ E] in
theorem gammaSum1496 (f g : (E →ₐ[ℚ] ℂ) → ℝ) (ε : ℝ)
    (h : ∀ σ, |f σ - g σ| ≤ ε) :
    |(∑ σ, f σ) - (∑ σ, g σ)| ≤ (Module.finrank ℚ E : ℝ) * ε := by
  simpa only [mul_zero, add_zero] using
    sumDrift186 f g 0 ε (by simpa only [add_zero] using h)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spanDistance1496
#print axioms Erdos366.Skeleton.Neutral.duplicate1496
#print axioms Erdos366.Skeleton.Neutral.duplicateNorm1496
#print axioms Erdos366.Skeleton.Neutral.logTight1496
#print axioms Erdos366.Skeleton.Neutral.gammaSum1496
