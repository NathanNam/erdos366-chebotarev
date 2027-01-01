import SK162Marker
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

theorem marker_nonneg {c κ : ℝ} (hc : 0 < c) (hk : 0 < κ) (I J : Band)
    (p : Nat.Primes) (r : ℝ) : 0 ≤ markerProfile c κ I J p r := by
  unfold markerProfile
  split
  · rename_i h
    have hr : 0 < r := by
      simpa using (lt_div_iff₀ hc).mp (J.mem_pos h.1)
    exact (div_pos (mul_pos hk (Echo.logp_pos p)) hr).le
  · exact le_rfl

omit [IsGalois ℚ E] in
theorem markerTop_pos (p : Nat.Primes) : 0 < markerTop d p :=
  div_pos (mul_pos (oldCap_pos d) (Echo.logp_pos p)) (Echo.p_pos p)

omit [IsGalois ℚ E] in
/-- The enlarged band contains its nominal scaled interval. -/
theorem marker_expanded (l : L) (I : Band) (s : ℝ) (hs : 0 < s) (G : ℕ)
    (r : ℝ) (hr : r/(share d l*s) ∈ I) : r ∈ expanded d l I s hs G := by
  have ht : 0 < share d l*s := mul_pos (by unfold share; positivity) hs
  have hδ := Real.exp_pos (-(Real.log (G:ℝ))^2)
  constructor
  · exact (mul_le_of_le_one_right (mul_pos ht I.pos).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ.le))).trans ((le_div_iff₀' ht).mp hr.1)
  · exact ((div_lt_iff₀' ht).mp hr.2).trans_le
      (le_mul_of_one_le_right (mul_pos ht I.hi_pos).le (Real.one_le_exp_iff.mpr hδ.le))

variable (a : Plan d G) (hc : currentBands d a) (i : ↥d.positiveMass)
  (z : L × Gal(E/ℚ) × Band) (hz : z ∈ a.current i) (J : Band) (p : Nat.Primes)

omit [IsGalois ℚ E] in
include hc hz in
/-- The common cap controls the reciprocal of every nominal current
frequency after leaf scaling. -/
theorem marker_reciprocal :
    1 ≤ reciprocalCap d * share d z.1 * z.2.2.lo := by
  have h1 : SlotEnergy.indicator d.marked i.val z.1 z.2.1 z.2.2.lo = 1 :=
    ite_eq_left (((hc i z.1 z.2.1).1 z.2.2.lo z.2.2.pos).mpr ⟨z.2.2,hz,z.2.2.lo_mem⟩)
  have hm : z.2.2.lo ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) := by
    by_contra he
    exact one_ne_zero (h1.symm.trans ((d.leafStep i.val z.1).off_grid z.2.1 _ z.2.2.pos he))
  have hl : (2:ℝ) ^ d.depth z.1 ≤ 2 ^ univ.sup d.depth :=
    pow_le_pow_right₀ (by norm_num) (Finset.le_sup (f := d.depth) (mem_univ _))
  rw [reciprocalCap, share, mul_assoc, ← div_eq_inv_mul, div_mul_div_comm,
    le_div_iff₀ (mul_pos d.mesh.positive (by positivity)),one_mul,mul_comm (d.mesh.z 0)]
  exact mul_le_mul hl hm.1 d.mesh.positive.le (by positivity)

omit [IsGalois ℚ E] in
include hc hz in
theorem marker_top (r : ℝ) (hr : 0 < r) :
    markerProfile (share d z.1) a.κ₀ z.2.2 J p r ≤ markerTop d p := by
  unfold markerProfile
  split
  · rename_i he
    have hp := Echo.p_pos p
    have hκ := a.pos
    have hS : 0 < share d z.1 := by unfold share; positivity
    have h := (le_div_iff₀ (mul_pos (mul_pos hS hκ) hp)).mp he.2.1
    have hx : a.κ₀ * p.val ≤ reciprocalCap d * r := by
      calc
        _ ≤ (reciprocalCap d * share d z.1 * z.2.2.lo) * (a.κ₀ * p.val) :=
          le_mul_of_one_le_left (mul_pos hκ hp).le (marker_reciprocal d a hc i z hz)
        _ = reciprocalCap d * (z.2.2.lo * (share d z.1 * a.κ₀ * p.val)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (oldCap_pos d).le
    rw [markerTop,div_le_div_iff₀ hr hp]
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_right hx (Echo.logp_pos p).le).trans_eq (by ring))
  · exact (markerTop_pos d p).le

omit [IsGalois ℚ E] in
include hc hz in
theorem marker_old (r : ℝ) (hr : 0 < r) :
    markerProfile (share d z.1) a.κ₀ z.2.2 J p r ≤
      (expanded d z.1 J 1 one_pos G).up 0 (markerTop d p) r := by
  by_cases h : r ∈ expanded d z.1 J 1 one_pos G
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (marker_top d a hc i z hz J p r hr)
  · rw [Band.up_of_notMem _ _ _ h, markerProfile, ite_eq_right]
    intro he
    exact h (marker_expanded d z.1 J 1 one_pos G r (by simpa only [mul_one] using he.1))

omit [IsGalois ℚ E] in
include hc hz in
theorem marker_new (r : ℝ) (hr : 0 < r) :
    markerProfile (share d z.1) a.κ₀ z.2.2 J p (p.val * r) ≤
      (expanded d z.1 z.2.2 a.κ₀ a.pos G).up 0 (markerTop d p) r := by
  have hp := Echo.p_pos p
  by_cases h : r ∈ expanded d z.1 z.2.2 a.κ₀ a.pos G
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (marker_top d a hc i z hz J p _ (mul_pos hp hr))
  · rw [Band.up_of_notMem _ _ _ h, markerProfile, ite_eq_right]
    intro he
    apply h
    refine marker_expanded d z.1 z.2.2 a.κ₀ a.pos G r ?_
    rw [show r/(share d z.1*a.κ₀) = p.val * r / (share d z.1*a.κ₀*p.val) by
      rw [mul_comm (share d z.1*a.κ₀), mul_div_mul_left _ _ hp.ne']]
    exact he.2

omit [IsGalois ℚ E] in
theorem marker_low (a : Plan d G) (_hc : currentBands d a) (i : ↥d.positiveMass)
    (z : L × Gal(E/ℚ) × Band) (_hz : z ∈ a.current i) (J : Band) (p : Nat.Primes)
    (r : ℝ) (hr : 0 < r) :
    r * markerProfile (share d z.1) a.κ₀ z.2.2 J p r ≤ a.κ₀ * Real.log p.val := by
  unfold markerProfile
  split
  · rw [mul_div_cancel₀ _ hr.ne']
  · rw [mul_zero]
    exact (mul_pos a.pos (Echo.logp_pos p)).le

omit [IsGalois ℚ E] in
include hc hz in
theorem marker_window : Window 0 (markerProfile (share d z.1) a.κ₀ z.2.2 J p) := by
  refine (Band.window_up _ _ _).of_le ?_
    (fun r _ => marker_nonneg (by unfold share; positivity) a.pos z.2.2 J p r)
    (marker_old d a hc i z hz J p)
  have hJ := J.measurableSet.preimage
    (show Measurable (fun r : ℝ => r/share d z.1) by fun_prop)
  have hI := z.2.2.measurableSet.preimage
    (show Measurable (fun r : ℝ => r/(share d z.1*a.κ₀*p.val)) by fun_prop)
  exact Measurable.ite (hJ.inter hI) (measurable_const.div measurable_id') measurable_const

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marker_nonneg
#print axioms Erdos366.Skeleton.Neutral.markerTop_pos
#print axioms Erdos366.Skeleton.Neutral.marker_expanded
#print axioms Erdos366.Skeleton.Neutral.marker_reciprocal
#print axioms Erdos366.Skeleton.Neutral.marker_top
#print axioms Erdos366.Skeleton.Neutral.marker_old
#print axioms Erdos366.Skeleton.Neutral.marker_new
#print axioms Erdos366.Skeleton.Neutral.marker_low
#print axioms Erdos366.Skeleton.Neutral.marker_window
