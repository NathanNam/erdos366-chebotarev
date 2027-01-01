import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-! An entrywise bounded pure kernel factors into integral local maps. -/
namespace Erdos366.Prices
open OAI.NumberTheory.Transcendence.Tensor
set_option autoImplicit false

/-- Normalize each local factor by a maximal entry. Gluing the maximizing
coordinates realizes their product as a single entry of the original kernel,
so it can be restored at any one of the sites without losing integrality. -/
theorem integral_factors {K X : Type} [Field K] [Finite X]
    (v : AbsoluteValue K ℝ) (L : Layout Plane X) (f : X → K)
    (h : L.Pure f) (hi : ∀ x, v (f x) ≤ 1)
    (s : Finset Plane) (hs : s.Nonempty) (hc : L.supp ⊆ s) :
    ∃ g : Plane → X → K, (∀ a, L.At a (g a)) ∧
      (∀ a ∈ s, ∀ x, v (g a x) ≤ 1) ∧ ∀ x, f x = ∏ a ∈ s, g a x := by
  classical
  obtain ⟨p,hp⟩ := hs
  by_cases hf : f = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro a _ x
      simp
    · intro x
      rw [hf, Finset.prod_eq_zero hp rfl]
      rfl
  obtain ⟨x₀,hx₀⟩ := Function.ne_iff.mp hf
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨u,hu,hprod⟩ := h.factor_nonempty s ⟨p,hp⟩ hc
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice (fun a => Finite.exists_max (fun x => v (u a x)))
  obtain ⟨z,hz⟩ := L.glue x₀ m
  have hmax (a : Plane) (x : X) : v (u a x) ≤ v (u a z) := by
    rw [hu a z (m a) (hz a)]
    exact hm a x
  have hx : ∏ a ∈ s, u a x₀ ≠ 0 := (hprod x₀) ▸ hx₀
  have hpos (a) (ha : a ∈ s) : 0 < v (u a z) :=
    lt_of_lt_of_le (v.pos (Finset.prod_ne_zero_iff.mp hx a ha)) (hmax a x₀)
  have hnz : f z ≠ 0 := by
    rw [hprod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha hzero
    have := hpos a ha
    simp [hzero] at this
  refine ⟨fun a x => (if a = p then f z else 1) * (u a x / u a z), ?_, ?_, ?_⟩
  · intro a x y e
    dsimp only
    rw [hu a x y e]
  · intro a ha x
    dsimp only
    rw [map_mul]
    have hq : v (if a = p then f z else 1) ≤ 1 := by
      split
      · exact hi z
      · simp
    refine (mul_le_mul_of_nonneg_right hq (v.nonneg _)).trans ?_
    rw [one_mul, map_div₀]
    exact (div_le_one (hpos a ha)).mpr (hmax a x)
  · intro x
    dsimp only
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← hprod, ← hprod]
    simp [hp]
    rw [mul_comm, div_mul_cancel₀ _ hnz]

end Erdos366.Prices
#print axioms Erdos366.Prices.integral_factors
