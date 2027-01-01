import SK184Cold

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

/- One bound for the actual primed signals. It is independent of the
band, the short basis and its selected row. The embedding varies over
the finite set of rational algebra embeddings. -/
omit [IsGalois ℚ E] in
theorem signalArch201 (a : Plan d G) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (j : tapIndex184 d a) (σ : Gal(E/ℚ)) (ω : (first d a).Ω) (φ : E →+* ℂ),
      ‖φ ((σ • signalY184 d a j ω : 𝓞 E) : E)‖ ≤ Real.exp A := by
  let f (i : tapIndex184 d a × Gal(E/ℚ) × (first d a).Ω × (E →ₐ[ℚ] ℂ)) :=
    ‖i.2.2.2 ((i.2.1 • signalY184 d a i.1 i.2.2.1 : 𝓞 E) : E)‖
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 0 B,le_max_left ..,fun j σ ω φ => ?_⟩
  have h := hB (Set.mem_range_self (f := f) (j,σ,ω,φ.toRatAlgHom))
  exact ((h.trans (le_max_right ..)).trans (le_add_of_nonneg_right zero_le_one)).trans
    (Real.add_one_le_exp _)

/- Triangle inequality on any finite subset of coordinates. The
estimate remains valid for the empty set. -/
omit [NumberField E] [IsGalois ℚ E] in
theorem finsetArch201 {I : Type} (J : Finset I) (χ : I → E) (Y : I → 𝓞 E)
    (φ : E →+* ℂ) {s Δ η A : ℝ}
    (hx : ∀ k ∈ J, ‖φ (χ k)‖ ≤ Real.exp (s * (-Δ + η)))
    (hy : ∀ k ∈ J, ‖φ (Y k : E)‖ ≤ Real.exp A) :
    ‖φ (∑ k ∈ J, χ k * (Y k : E))‖ ≤
      Real.exp (s * (-Δ + η) + A + Real.log (J.card : ℝ)) := by
  have hc : (J.card : ℝ) ≤ Real.exp (Real.log (J.card : ℝ)) := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) J.card) with h | h
    · exact h.ge.trans (Real.exp_pos _).le
    · exact (Real.exp_log h).symm.le
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ J, Real.exp (s * (-Δ + η) + A) := by
      apply sum_le_sum
      intro k hk
      rw [map_mul,norm_mul,Real.exp_add]
      exact mul_le_mul (hx k hk) (hy k hk) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm,Real.exp_add (s * (-Δ + η) + A)]
      exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

/- A short row acting on the integral coordinates, before any
denominator is cleared. -/
omit [NumberField E] [IsGalois ℚ E] in
theorem sumArch201 {I : Type} [Fintype I] (χ : I → E) (Y : I → 𝓞 E)
    (φ : E →+* ℂ) {s Δ η A : ℝ}
    (hx : ∀ k, ‖φ (χ k)‖ ≤ Real.exp (s * (-Δ + η)))
    (hy : ∀ k, ‖φ (Y k : E)‖ ≤ Real.exp A) :
    ‖φ (∑ k, χ k * (Y k : E))‖ ≤
      Real.exp (s * (-Δ + η) + A + Real.log (Fintype.card I : ℝ)) := by
  exact finsetArch201 univ χ Y φ (fun k _ => hx k) (fun k _ => hy k)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signalArch201
#print axioms Erdos366.Skeleton.Neutral.finsetArch201
#print axioms Erdos366.Skeleton.Neutral.sumArch201
