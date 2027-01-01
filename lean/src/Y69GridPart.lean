import Y69GridHeight

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

/-- Round down inside the band. The residual band is measurable, even at
the threshold, where all equality cases stay on the upper tile. -/
theorem grid_partition {q : Nat.Primes} {z : Tilt q} (hz : z ≠ 0)
    {X : ℝ} {f : ℝ → ℝ} (hf : Window 0 f) (k : ℕ) (hk : (k:ℝ)*nu q z ≤ X)
    {b : Set ℝ} (hb : IsBand b) (hbound : ∀ u ∈ b, f u ≤ (((k:ℝ)+1)*nu q z)/u) :
    ∃ g, Steps q X g ∧ (∀ u, 0 ≤ g u) ∧ (∀ u ∉ b, g u = 0) ∧
      ∀ u ∈ b, g u ≤ f u ∧ f u ≤ g u + nu q z / u := by
  induction k generalizing b with
  | zero =>
    refine ⟨level b ((0:ℝ)*nu q z), by simpa only [Nat.cast_zero] using grid_tile hb hz 0 hk,?_,?_,?_⟩
    · intro u
      simp [level]
    · intro u hu
      exact indicator_of_notMem hu _
    · intro u hu
      simp only [level,indicator_of_mem hu,zero_mul,zero_div,zero_add]
      exact ⟨hf.le (hb.pos hu),by simpa using hbound u hu⟩
  | succ k ih =>
    let c := ((k:ℝ)+1)*nu q z
    let r := b ∩ {u : ℝ | c/u ≤ f u}
    have hc : 0 ≤ c := mul_nonneg (by positivity) (height_nonneg q z)
    have hr : IsBand r := hb.subset inter_subset_left
      (hb.measurable.inter (measurableSet_le (measurable_const.div measurable_id') hf.measurable))
    have he : IsBand (b \ r) :=
      hb.subset sdiff_subset (hb.measurable.diff hr.measurable)
    have hk' : (k:ℝ)*nu q z ≤ X :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (height_nonneg q z)).trans hk
    have ht : Steps q X (level r c) := by
      simpa only [Nat.cast_succ,c] using grid_tile hr hz (k+1) hk
    have hrem (u : ℝ) (hu : u ∈ b \ r) : f u ≤ c/u :=
      le_of_not_ge fun h => hu.2 ⟨hu.1,h⟩
    obtain ⟨g,hg,hpos,hout,happrox⟩ := ih hk' he hrem
    have hzero {u : ℝ} (hu : u ∈ r) : g u = 0 :=
      hout u fun h => h.2 hu
    refine ⟨g ⊔ level r c, Steps.join hg ht ?_,?_,?_,?_⟩
    · intro u hu
      by_cases h : u ∈ r
      · rw [hzero h,level,indicator_of_mem h,min_eq_left (div_nonneg hc hu.le)]
      · rw [level,indicator_of_notMem h,min_eq_right (hpos u)]
    · intro u
      exact le_sup_of_le_left (hpos u)
    · intro u hu
      have hd : u ∉ b \ r := fun h => hu h.1
      have h : u ∉ r := fun h => hu h.1
      rw [Pi.sup_apply,hout u hd,level,indicator_of_notMem h,sup_idem]
    · intro u hu
      change max (g u) (level r c u) ≤ f u ∧ f u ≤ max (g u) (level r c u) + nu q z / u
      rw [level]
      by_cases h : u ∈ r
      · rw [hzero h,indicator_of_mem h,max_eq_right (div_nonneg hc (hb.pos hu).le)]
        refine ⟨h.2,?_⟩
        rw [← add_div]
        have heq : c + nu q z = (((k+1:ℕ):ℝ)+1)*nu q z := by
          rw [Nat.cast_succ,add_mul ((k:ℝ)+1),one_mul]
        rw [heq]
        exact hbound u hu
      · rw [indicator_of_notMem h,max_eq_left (hpos u)]
        exact happrox u ⟨hu,h⟩

end
end Erdos366.Cyclic
