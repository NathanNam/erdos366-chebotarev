import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
import OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Real NumberField Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (Basis finrank)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} {E : Place K → ℝ}

/-- Finite-place constraints do not change as the archimedean radius grows. -/
def lattice183 (g : Place K → V → ℝ) : Set V :=
  {x | ∀ v : FinPlace K, g (.fin v) x ≤ 1}

/-- Actual logarithmic radius, with the irrelevant value zero at the zero vector. -/
def radius183 (g : Place K → V → ℝ) (x : V) : ℝ :=
  log (⨆ v : InfinitePlace K, g (.inf v) x)

abbrev minima183 (g : Place K → V → ℝ) : ℕ → ℝ :=
  minimum K (lattice183 g) (radius183 g)

omit [FiniteDimensional K V] [Module K V] [AddCommGroup V] in
theorem latticeMem183 {x : V} {t : ℝ} (hx : x ∈ ball g t) :
    x ∈ lattice183 g := by
  intro v
  simpa [arch] using hx (.fin v)

omit [FiniteDimensional K V] in
theorem ballIff183 (hg : Good g) {x : V} (hx : x ≠ 0) {t : ℝ} :
    x ∈ ball g t ↔ x ∈ lattice183 g ∧ radius183 g x ≤ t := by
  have pos : 0 < ⨆ v : InfinitePlace K, g (.inf v) x :=
    (hg.pos (.inf (Classical.ofNonempty : InfinitePlace K)) hx).trans_le
      (le_ciSup (Set.finite_range (fun v => g (.inf v) x)).bddAbove Classical.ofNonempty)
  rw [radius183,log_le_iff_le_exp pos]
  constructor
  · intro h
    refine ⟨latticeMem183 h, ciSup_le fun v => ?_⟩
    simpa [arch] using h (.inf v)
  · rintro ⟨hf,hi⟩ (v|v)
    · rw [arch_eq (by simp)]
      exact (le_ciSup (Set.finite_range (fun v => g (.inf v) x)).bddAbove v).trans hi
    · simpa [arch] using hf v

omit [FiniteDimensional K V] in
theorem spanUp183 (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    lowSpan K Set.univ (height g) t ≤
    lowSpan K (lattice183 g) (radius183 g) (t + fieldLoss K + mean E) := by
  refine lowSpan_le fun x _ hx => ?_
  by_cases h : x = 0
  · rw [h]
    exact Submodule.zero_mem _
  obtain ⟨c,hc,hy⟩ := hg.represent hE x
  obtain ⟨hm,hr⟩ := (ballIff183 hg (smul_ne_zero hc h)).mp hy
  have he := mem_lowSpan (K := K) (h := radius183 g) hm
    (hr.trans (add_le_add_left (add_le_add_left hx _) _))
  simpa [hc] using Submodule.smul_mem _ c⁻¹ he

omit [FiniteDimensional K V] in
theorem spanDown183 (hg : Good g) (t : ℝ) :
    lowSpan K (lattice183 g) (radius183 g) t ≤ lowSpan K Set.univ (height g) t := by
  refine lowSpan_le fun x h hx => ?_
  by_cases he : x = 0
  · rw [he]
    exact Submodule.zero_mem _
  exact mem_lowSpan (Set.mem_univ _) (hg.height_le_of_mem
    ((ballIff183 hg he).mpr ⟨h,hx⟩) he)

/-- The physically constrained successive radii are attained. -/
theorem discrete183 (hg : Good g) (hE : Rounds g E) :
    DiscreteCost K (lattice183 g) (radius183 g) where
  span := by
    apply eq_top_iff.mpr
    intro x _
    have ht := spanUp183 hg hE (height g x) (mem_lowSpan (Set.mem_univ _) le_rfl)
    exact Submodule.span_mono (fun _ hx => hx.1) ht
  finite t := by
    apply ((hg.finite t).image (radius183 g)).subset
    apply Set.image_mono
    rintro x hx
    by_cases he : x = 0
    · rw [he]
      exact hg.zero_mem_ball _
    exact (ballIff183 hg he).mpr hx

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lattice183
#print axioms Erdos366.Skeleton.Neutral.radius183
#print axioms Erdos366.Skeleton.Neutral.minima183
#print axioms Erdos366.Skeleton.Neutral.latticeMem183
#print axioms Erdos366.Skeleton.Neutral.ballIff183
#print axioms Erdos366.Skeleton.Neutral.spanUp183
#print axioms Erdos366.Skeleton.Neutral.spanDown183
#print axioms Erdos366.Skeleton.Neutral.discrete183
