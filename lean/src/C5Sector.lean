import C5Drift
import Mathlib.Analysis.Convex.Cone.InnerDual

/-! Prices, 1919–1964. Represent the directions of a sector by the unit
vectors of a closed convex cone. This also works for cones that are not
contained in any open semicircle. -/
namespace Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology MeasureTheory
open scoped Classical Real RealInnerProductSpace
noncomputable section
set_option autoImplicit false

/-- The negative polar of the cone of directions. -/
def sectorRear (C : ProperCone ℝ Plane) : Set Plane :=
  {x | ∀ y ∈ C, ⟪y, x⟫ ≤ 0}

/-- The condition defining the rear cone can be tested just on the arc. -/
theorem mem_sectorRear {C : ProperCone ℝ Plane} {x : Plane} :
    x ∈ sectorRear C ↔ ∀ y ∈ C, ‖y‖ = 1 → ⟪y, x⟫ ≤ 0 := by
  refine ⟨fun h y hy _ => h y hy, fun h y hy => ?_⟩
  by_cases hz : y = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have he : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']
  have hh := h _ (C.smul_mem hy (inv_pos.mpr hp).le) he
  rw [real_inner_smul_left] at hh
  exact nonpos_of_mul_nonpos_right hh (inv_pos.mpr hp)

/-- Radius in the square coordinates used to choose the rear positions. -/
def squareRadius (x : Plane) : ℝ := max |x 0| |x 1|

theorem squareRadius_pos {y : Plane} (hy0 : y ≠ 0) : 0 < squareRadius y := by
  by_contra! hle
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hle
  apply hy0
  apply PiLp.ext
  intro i
  fin_cases i
  · exact abs_nonpos_iff.mp h₀
  · exact abs_nonpos_iff.mp h₁

/-- The unit-square boundary specification. The sites may include redundant
boundary points and must span every intersection of a side with the rear cone. -/
structure SquareRear (C : ProperCone ℝ Plane) (D : Finset Plane) : Prop where
  sites : ∀ x ∈ D, x ∈ sectorRear C ∧ squareRadius x = 1
  hull : ∀ x ∈ sectorRear C, squareRadius x = 1 → x ∈ convexHull ℝ (D : Set Plane)

/-- Angular width of a single site over the closed sector. -/
def sectorWidth (C : ProperCone ℝ Plane) (u : Plane) : ℝ :=
  1/2 * ∫ θ in (0:ℝ)..2*π, {θ | normal θ ∈ C}.indicator (projection u) θ

namespace SquareRear
variable {C : ProperCone ℝ Plane} {D : Finset Plane} (h : SquareRear C D)
include h

theorem zero_notMem : 0 ∉ D := by
  intro hz
  have he := (h.sites 0 hz).2
  simp [squareRadius] at he

/-- Nested sectors give the reverse containment for rear points. -/
theorem nested {B : ProperCone ℝ Plane} {E : Finset Plane} (k : SquareRear B E)
    (hle : B ≤ C) : (D : Set Plane) ⊆ convexHull ℝ (E : Set Plane) := by
  intro x hx
  obtain ⟨hy, hr⟩ := h.sites x hx
  exact k.hull x (fun n hn => hy n (hle hn)) hr

/-- The common point on the ray opposite the vertical lies in the hull. -/
theorem vertical_point {y : Plane} (hy0 : y ≠ 0)
    (hy : ∀ z ∈ C, ‖z‖ = 1 → 0 ≤ ⟪z, y⟫) :
    (squareRadius y)⁻¹ • -y ∈ convexHull ℝ (D : Set Plane) := by
  have hr := squareRadius_pos hy0
  let a := (squareRadius y)⁻¹
  have ha : 0 < a := inv_pos.mpr hr
  have he : squareRadius (a • -y) = 1 := by
    simp only [squareRadius, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, abs_mul,
      abs_neg, abs_of_pos ha, ← mul_max_of_nonneg _ _ ha.le]
    exact inv_mul_cancel₀ hr.ne'
  have hx : a • -y ∈ sectorRear C := by
    apply mem_sectorRear.mpr
    intro z hz hu
    rw [real_inner_smul_right, inner_neg_right]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (neg_nonpos.mpr (hy z hz hu))
  exact h.hull _ hx he

theorem nonempty {y : Plane} (hy0 : y ≠ 0)
    (hy : ∀ z ∈ C, ‖z‖ = 1 → 0 ≤ ⟪z, y⟫) : D.Nonempty := by
  have hp := h.vertical_point hy0 hy
  rcases D.eq_empty_or_nonempty with he | hd
  · simp [he] at hp
  exact hd

/-- Testing all the rear sites recovers exactly the closed sector.
Separate an excluded direction, then scale the separating vector to
the square boundary and use the convex hull of the listed sites. -/
theorem mem_iff (θ : ℝ) : normal θ ∈ C ↔ ∀ x ∈ D, projection x θ ≤ 0 := by
  constructor
  · intro hn x hx
    rw [← projection_eq, real_inner_comm]
    exact (h.sites x hx).1 _ hn
  intro hall
  by_contra hn
  obtain ⟨y,hy,hneg⟩ := C.hyperplane_separation' hn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hneg
  have ha := inv_pos.mpr (squareRadius_pos hy0)
  have hx := h.vertical_point hy0 (fun x hxc _ => hy x hxc)
  have hc : Convex ℝ {x : Plane | ⟪normal θ, x⟫ ≤ 0} :=
    convex_halfSpace_le ((innerₗ Plane) (normal θ)).isLinear _
  have hsub : (D : Set Plane) ⊆ {x : Plane | ⟪normal θ, x⟫ ≤ 0} := by
    intro x hx'
    change ⟪normal θ, x⟫ ≤ 0
    rw [real_inner_comm, projection_eq]
    exact hall x hx'
  have hu : ⟪normal θ, (squareRadius y)⁻¹ • -y⟫ ≤ 0 := convexHull_min hsub hc hx
  rw [real_inner_smul_right, inner_neg_right] at hu
  exact (mul_pos ha (neg_pos.mpr hneg)).not_ge hu

theorem ae_mem : ∀ᵐ θ : ℝ, θ ∈ rearInterior D ↔ normal θ ∈ C := by
  rcases D.eq_empty_or_nonempty with he | hd
  · refine Eventually.of_forall fun θ => ?_
    rw [h.mem_iff]
    simp [he, rearInterior]
  filter_upwards [ae_rear_ne_zero hd h.zero_notMem] with θ hθ
  rw [h.mem_iff, ← Finset.sup'_le_iff hd (fun x => projection x θ), ← suppDir_eq hd,
    le_iff_lt_or_eq, or_iff_left hθ, suppDir_eq hd, Finset.sup'_lt_iff]
  rfl

theorem drift_eq (u : Plane) : drift D u = sectorWidth C u := by
  unfold drift sectorWidth
  refine congrArg _ (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [h.ae_mem] with θ hθ
  intro _
  change θ ∈ rearInterior D ↔ θ ∈ {θ | normal θ ∈ C} at hθ
  by_cases hθ' : θ ∈ rearInterior D
  · exact (Set.indicator_of_mem hθ' _).trans (Set.indicator_of_mem (hθ.mp hθ') _).symm
  · exact (Set.indicator_of_notMem hθ' _).trans
      (Set.indicator_of_notMem (mt hθ.mpr hθ') _).symm

theorem tendsto_width (u : Plane) :
    Tendsto (fun R : ℝ => circleWidth (insert u (D.image fun x => R • x)) -
      circleWidth (insert 0 (D.image fun x => R • x))) atTop (𝓝 (sectorWidth C u)) := by
  rw [← h.drift_eq]
  rcases D.eq_empty_or_nonempty with he | hd
  · simp only [he, Finset.image_empty, show insert u (∅ : Finset Plane) = {u} by simp,
      show insert (0 : Plane) (∅ : Finset Plane) = {0} by simp, circleWidth_singleton, sub_zero]
    have e : rearInterior ∅ = Set.univ := by ext; simp [rearInterior]
    rw [drift, e, Set.indicator_univ, integral_projection, mul_zero]
    exact tendsto_const_nhds
  exact tendsto_drift hd h.zero_notMem u

end SquareRear

#print axioms SquareRear.nonempty
#print axioms SquareRear.nested
#print axioms SquareRear.drift_eq
#print axioms SquareRear.tendsto_width
end
end Erdos366.Prices.Cone
