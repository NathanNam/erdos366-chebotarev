import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false

variable {R : Type} [CommRing R] (σ : R →+* ℂ)

/-- The powers of one small real unit suffice for the real approximation. -/
theorem closure_real {q : ℕ} (hq : 1 < q) (hu : ∃ u, σ u = (q : ℂ)⁻¹)
    (x : ℝ) : (x : ℂ) ∈ σ.range.topologicalClosure := by
  let A : Subring ℝ := σ.range.comap Complex.ofRealHom
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have dense : Dense (A : Set ℝ) := by
    apply A.toAddSubgroup.dense_of_not_isolated_zero
    intro ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hq')
    have h : (q : ℝ)⁻¹ ∈ A := by
      change (((q : ℝ)⁻¹ : ℝ) : ℂ) ∈ σ.range
      rw [Complex.ofReal_inv,Complex.ofReal_natCast]
      exact RingHom.mem_range.mpr hu
    exact ⟨_, A.pow_mem h n, pow_pos (inv_pos.mpr (zero_lt_one.trans hq')) _, hn⟩
  have hi : Complex.ofReal '' (A : Set ℝ) ⊆ (σ.range : Set ℂ) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ht
  exact closure_mono hi (image_closure_subset_closure_image Complex.continuous_ofReal
    ⟨x,dense x,rfl⟩)

/-- A real unit smaller than one and one nonreal coefficient give
the density required for Spectral 4339–4348. -/
theorem coefficient_dense {q : ℕ} (hq : 1 < q) (hu : ∃ u, σ u = (q : ℂ)⁻¹)
    (ha : ∃ a, (σ a).im ≠ 0) : DenseRange σ := by
  obtain ⟨a,ha⟩ := ha
  intro z
  change z ∈ σ.range.topologicalClosure
  let t := z.im / (σ a).im
  have he : z = ((z.re - t * (σ a).re : ℝ) : ℂ) + (t : ℂ) * σ a := by
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im,t,ha]
  have h : σ a ∈ σ.range.topologicalClosure :=
    σ.range.le_topologicalClosure (RingHom.mem_range.mpr ⟨a,rfl⟩)
  rw [he]
  exact σ.range.topologicalClosure.add_mem (closure_real σ hq hu _)
    (σ.range.topologicalClosure.mul_mem (closure_real σ hq hu t) h)

end
end Erdos366.Phase
