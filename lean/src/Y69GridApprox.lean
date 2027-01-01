import Y69GridPart

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

/-- Approximate a measurable window from below by disjoint tiles with
actual bracket energies. The residual is pointwise bounded by a single
tile on the original band. -/
theorem approximate {q : Nat.Primes} {w : Tilt q} (hw : w ≠ 0) (hx : 0 < nu q w)
    {b : Set ℝ} (hb : IsBand b) {f : ℝ → ℝ} (hf : Window 0 f)
    (hbnd : ∀ u, 0 < u → f u ≤ level b (nu q w) u) {ε : ℝ} (he : 0 < ε) :
    ∃ g, Steps q (nu q w) g ∧ (∀ u, 0 < u → g u ≤ f u) ∧
      (∀ u, 0 < u → f u ≤ g u + level b ε u) := by
  obtain ⟨z,hz,hδ,k,hk⟩ := grid_root hw (lt_min he hx)
  have hupp (u : ℝ) (hu : u ∈ b) : f u ≤ (((k:ℝ)+1)*nu q z)/u := by
    have h := hbnd u (hb.pos hu)
    rw [level,indicator_of_mem hu] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ (hb.pos hu).le)
    rw [add_mul,one_mul,hk]
    exact le_add_of_nonneg_right (height_nonneg q z)
  obtain ⟨g,hg,_,hout,hgrid⟩ := grid_partition hz hf k hk.le hb hupp
  refine ⟨g,hg,?_,?_⟩
  · intro u hu
    by_cases h : u ∈ b
    · exact (hgrid u h).1
    · rw [hout u h]
      exact hf.le hu
  · intro u hu
    by_cases h : u ∈ b
    · rw [level,indicator_of_mem h]
      exact (hgrid u h).2.trans (add_le_add_right
        (div_le_div_of_nonneg_right (hδ.trans (min_le_left _ _)) hu.le) _)
    · have h' := hbnd u hu
      rw [level,indicator_of_notMem h] at h'
      rw [hout u h,level,indicator_of_notMem h,add_zero]
      exact h'

end
end Erdos366.Cyclic
