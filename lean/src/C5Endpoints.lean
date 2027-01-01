import C5Sector

/-! The four actual side intersections of Prices, lines 1952–1964.
The empty intersection contributes nothing and a singleton contributes only one site. -/
namespace Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor
open Set
open scoped Classical RealInnerProductSpace
noncomputable section
set_option autoImplicit false

/-- On a side of the square, coordinate i is fixed and the other varies. -/
def sidePoint (i : Fin 2) (a t : ℝ) : Plane :=
  WithLp.toLp 2 fun j => if j = i then a else t

theorem sidePoint_apply (i j : Fin 2) (a t : ℝ) :
    sidePoint i a t j = if j = i then a else t := rfl

theorem sidePoint_continuous (i : Fin 2) (a : ℝ) : Continuous (sidePoint i a) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun t j =>
    if j = i then a else t) (continuous_pi fun j => ?_)
  by_cases h : j = i
  · simp only [h, ite_true]
    exact continuous_const
  · simp only [h, ite_false]
    exact continuous_id

theorem sidePoint_segment (i : Fin 2) (a : ℝ) {l u t : ℝ}
    (hl : l ≤ t) (hu : t ≤ u) :
    sidePoint i a t ∈ segment ℝ (sidePoint i a l) (sidePoint i a u) := by
  have h : t ∈ segment ℝ l u := (segment_eq_Icc (hl.trans hu)).symm ▸
    (show t ∈ Icc l u from ⟨hl, hu⟩)
  obtain ⟨r,s,hr,hs,e,he⟩ := h
  refine ⟨r,s,hr,hs,e,?_⟩
  apply PiLp.ext
  intro j
  simp only [PiLp.add_apply, PiLp.smul_apply, sidePoint_apply, smul_eq_mul]
  by_cases hji : j = i
  · rw [ite_eq_left hji, ite_eq_left hji, ite_eq_left hji, ← add_mul, e, one_mul]
  · simpa only [ite_eq_right hji] using (show r * l + s * u = t from he)

/-- The portion of the side in the negative polar. -/
def sideAt (C : ProperCone ℝ Plane) (R : ℝ) (i : Fin 2) (a : ℝ) : Set ℝ :=
  Icc (-R) R ∩ {t | sidePoint i a t ∈ sectorRear C}

/-- At radius one the side endpoints will give the fixed labels. -/
def sideSection (C : ProperCone ℝ Plane) (i : Fin 2) (a : ℝ) : Set ℝ :=
  sideAt C 1 i a

theorem sideSection_compact (C : ProperCone ℝ Plane) (i : Fin 2) (a : ℝ) :
    IsCompact (sideSection C i a) := by
  refine isCompact_Icc.inter_right ?_
  rw [show {t | sidePoint i a t ∈ sectorRear C} =
      ⋂ y ∈ C, {t | ⟪y, sidePoint i a t⟫ ≤ 0} by
    ext t; simp only [mem_ofPred_eq, sectorRear, mem_iInter]]
  exact isClosed_biInter fun y _ => isClosed_le
    (continuous_const.inner (𝕜 := ℝ) (sidePoint_continuous i a)) continuous_const

theorem sideSection_interval {C : ProperCone ℝ Plane} {i : Fin 2} {a l u : ℝ}
    (hl : IsLeast (sideSection C i a) l) (hu : IsGreatest (sideSection C i a) u) :
    sideSection C i a = Icc l u := by
  refine Subset.antisymm (fun t ht => ⟨hl.2 ht, hu.2 ht⟩) ?_
  intro t ht
  refine ⟨⟨hl.1.1.1.trans ht.1, ht.2.trans hu.1.1.2⟩, ?_⟩
  intro y hy
  have hc : Convex ℝ {x : Plane | ⟪y, x⟫ ≤ 0} :=
    convex_halfSpace_le ((innerₗ Plane) y).isLinear _
  exact hc.segment_subset (hl.1.2 y hy) (hu.1.2 y hy) (sidePoint_segment i a ht.1 ht.2)

/-- The minimum and maximum, taken only for nonempty intersections. -/
def sideEnds (C : ProperCone ℝ Plane) (i : Fin 2) (a : ℝ) : Finset Plane :=
  if h : (sideSection C i a).Nonempty then
    {sidePoint i a ((sideSection_compact C i a).exists_isLeast h).choose,
     sidePoint i a ((sideSection_compact C i a).exists_isGreatest h).choose}
  else ∅

theorem sideEnds_card (C : ProperCone ℝ Plane) (i : Fin 2) (a : ℝ) :
    (sideEnds C i a).card ≤ 2 := by
  unfold sideEnds
  split
  · exact Finset.card_le_two
  · simp

theorem mem_sideEnds {C : ProperCone ℝ Plane} {i : Fin 2} {a : ℝ} {x : Plane} :
    x ∈ sideEnds C i a ↔ ∃ t, (IsLeast (sideSection C i a) t ∨
      IsGreatest (sideSection C i a) t) ∧ x = sidePoint i a t := by
  unfold sideEnds
  split
  next h =>
    have hl := ((sideSection_compact C i a).exists_isLeast h).choose_spec
    have hu := ((sideSection_compact C i a).exists_isGreatest h).choose_spec
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl hl, rfl⟩
      · exact ⟨_, Or.inr hu, rfl⟩
    · rintro ⟨t, ht|ht, rfl⟩
      · exact Or.inl (congrArg (sidePoint i a) (ht.unique hl))
      · exact Or.inr (congrArg (sidePoint i a) (ht.unique hu))
  next h =>
    refine iff_of_false (Finset.notMem_empty _) ?_
    rintro ⟨t, ht|ht, _⟩ <;> exact h ⟨t, ht.1⟩

/-- Union over both coordinates and both signs. -/
def squareEnds (C : ProperCone ℝ Plane) : Finset Plane :=
  (sideEnds C 0 1 ∪ sideEnds C 0 (-1)) ∪ (sideEnds C 1 1 ∪ sideEnds C 1 (-1))

theorem squareEnds_card (C : ProperCone ℝ Plane) : (squareEnds C).card ≤ 8 := by
  have h (i : Fin 2) : (sideEnds C i 1 ∪ sideEnds C i (-1)).card ≤ 4 :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add (sideEnds_card C i 1) (sideEnds_card C i (-1)))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h 0) (h 1))

theorem mem_squareEnds {C : ProperCone ℝ Plane} {x : Plane} :
    x ∈ squareEnds C ↔ ∃ i a, |a| = 1 ∧ x ∈ sideEnds C i a := by
  simp only [squareEnds, Finset.mem_union]
  constructor
  · rintro ((h|h)|(h|h))
    · exact ⟨0,1,abs_one, h⟩
    · exact ⟨0,-1,by simp, h⟩
    · exact ⟨1,1,abs_one, h⟩
    · exact ⟨1,-1,by simp, h⟩
  · rintro ⟨i,a,ha,h⟩
    rcases (abs_eq zero_le_one).mp ha with rfl|rfl <;> fin_cases i <;> tauto

theorem squareRadius_side {i : Fin 2} {a t : ℝ}
    (ha : |a| = 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    squareRadius (sidePoint i a t) = 1 := by
  have h := abs_le.mpr ht
  fin_cases i <;> simp [squareRadius, sidePoint_apply, ha, max_eq_left h, max_eq_right h]

theorem squareRadius_sides {x : Plane} (h : squareRadius x = 1) :
    ∃ i a t, |a| = 1 ∧ t ∈ Icc (-1 : ℝ) 1 ∧ x = sidePoint i a t := by
  rcases max_eq_iff.mp h with ⟨ha,ht⟩ | ⟨ha,ht⟩
  · refine ⟨0,x 0,x 1,ha,abs_le.mp (ht.trans_eq ha),?_⟩
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [sidePoint_apply]
  · refine ⟨1,x 1,x 0,ha,abs_le.mp (ht.trans_eq ha),?_⟩
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [sidePoint_apply]

/-- Literal endpoints of the intersections, with no extra boundary sites. -/
theorem squareEnds_spec (C : ProperCone ℝ Plane) : SquareRear C (squareEnds C) := by
  constructor
  · intro x hx
    obtain ⟨i,a,ha,h⟩ := mem_squareEnds.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_sideEnds.mp h
    have hmem : t ∈ sideSection C i a := ht.elim (fun h => h.1) (fun h => h.1)
    exact ⟨hmem.2, squareRadius_side ha hmem.1⟩
  · intro x hx h
    obtain ⟨i,a,t,ha,ht,rfl⟩ := squareRadius_sides h
    have hmem : t ∈ sideSection C i a := ⟨ht,hx⟩
    obtain ⟨l,hl⟩ := (sideSection_compact C i a).exists_isLeast ⟨t,hmem⟩
    obtain ⟨u,hu⟩ := (sideSection_compact C i a).exists_isGreatest ⟨t,hmem⟩
    have hm (s : ℝ) (hs : IsLeast (sideSection C i a) s ∨ IsGreatest (sideSection C i a) s) :
        sidePoint i a s ∈ convexHull ℝ (squareEnds C : Set Plane) :=
      subset_convexHull ℝ _ (mem_squareEnds.mpr ⟨i,a,ha, mem_sideEnds.mpr ⟨s,hs,rfl⟩⟩)
    exact (convex_convexHull ℝ _).segment_subset (hm l (.inl hl)) (hm u (.inr hu))
      (sidePoint_segment i a (hl.2 hmem) (hu.2 hmem))

theorem squareEnds_nonempty {C : ProperCone ℝ Plane} {y : Plane} (hy0 : y ≠ 0)
    (hy : ∀ z ∈ C, ‖z‖ = 1 → 0 ≤ ⟪z, y⟫) : (squareEnds C).Nonempty :=
  (squareEnds_spec C).nonempty hy0 hy

theorem exists_squareRear (C : ProperCone ℝ Plane) :
    ∃ D : Finset Plane, D.card ≤ 8 ∧ SquareRear C D :=
  ⟨_, squareEnds_card C, squareEnds_spec C⟩

/-! Transport to the actual square of radius R. Only positive dilations
are needed, so both the order of the endpoints and the cone are preserved. -/

/-- Endpoints of the four side intersections at radius R, expressed
directly using the coordinates of the square of that radius. -/
def rearEndpoints (C : ProperCone ℝ Plane) (R : ℝ) : Set Plane :=
  {x | ∃ i a, |a| = R ∧ ∃ t, (IsLeast (sideAt C R i a) t ∨
    IsGreatest (sideAt C R i a) t) ∧ x = sidePoint i a t}

theorem squareEnds_unit (C : ProperCone ℝ Plane) :
    (squareEnds C : Set Plane) = rearEndpoints C 1 := by
  ext x
  simp only [Finset.mem_coe, mem_squareEnds, mem_sideEnds, rearEndpoints, mem_ofPred_eq]
  rfl

theorem sidePoint_scale (i : Fin 2) (k a t : ℝ) :
    sidePoint i (k*a) (k*t) = k • sidePoint i a t := by
  apply PiLp.ext
  intro j
  by_cases h : j = i <;> simp [PiLp.smul_apply, sidePoint_apply, h]

theorem sideAt_scale {k : ℝ} (hk : 0 < k) (C : ProperCone ℝ Plane) (R : ℝ)
    (i : Fin 2) (a : ℝ) :
    sideAt C (k*R) i (k*a) = (fun x => k*x) '' sideAt C R i a := by
  have he (u : ℝ) : k * u ≤ 0 ↔ u ≤ 0 := by
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ hk (b := u) (c := 0))
  have h (t : ℝ) : k*t ∈ sideAt C (k*R) i (k*a) ↔ t ∈ sideAt C R i a := by
    simp only [sideAt, mem_inter_iff, mem_Icc, ← mul_neg, mul_le_mul_iff_right₀ hk,
      mem_ofPred_eq, sidePoint_scale, sectorRear, real_inner_smul_right, he]
  refine Subset.antisymm (fun t ht => ?_) ?_
  · refine ⟨k⁻¹ * t, (h _).mp ?_, mul_inv_cancel_left₀ hk.ne' _⟩
    rwa [mul_inv_cancel_left₀ hk.ne']
  · rintro _ ⟨t,ht,rfl⟩
    exact (h t).mpr ht

theorem rearEndpoints_scale {k R : ℝ} (hk : 0 < k) {C : ProperCone ℝ Plane}
    {x : Plane} (hx : x ∈ rearEndpoints C R) : k • x ∈ rearEndpoints C (k*R) := by
  obtain ⟨i,a,ha,t,ht,rfl⟩ := hx
  refine ⟨i,k*a,by rw [abs_mul, abs_of_pos hk, ha],k*t, ?_, (sidePoint_scale i k a t).symm⟩
  have hm : Monotone (fun x => k*x) := fun _ _ h => mul_le_mul_of_nonneg_left h hk.le
  rw [sideAt_scale hk]
  exact ht.imp hm.map_isLeast hm.map_isGreatest

/-- The sites obtained by dilation are exactly the source's rear points.
This identifies the moving sets with a single fixed finite set of labels. -/
theorem squareEnds_scaled (C : ProperCone ℝ Plane) {R : ℝ} (hR : 0 < R) :
    ((squareEnds C).image (fun x => R • x) : Set Plane) = rearEndpoints C R := by
  rw [Finset.coe_image, squareEnds_unit]
  refine Subset.antisymm ?_ (fun x hx => ?_)
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [mul_one] using rearEndpoints_scale hR hx
  · refine ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hR.ne' _⟩
    simpa only [inv_mul_cancel₀ hR.ne'] using rearEndpoints_scale (inv_pos.mpr hR) hx

/-- The boundary part of the rear cone lies in the convex hull of the endpoints. -/
theorem rearEndpoints_hull {C : ProperCone ℝ Plane} {R : ℝ} (hR : 0 < R)
    {x : Plane} (hx : x ∈ sectorRear C) (hr : squareRadius x = R) :
    x ∈ convexHull ℝ (rearEndpoints C R) := by
  have hp := inv_pos.mpr hR
  have hu : squareRadius (R⁻¹ • x) = 1 := by
    simp only [squareRadius, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hp,
      ← mul_max_of_nonneg _ _ hp.le]
    change R⁻¹ * squareRadius x = 1
    rw [hr, inv_mul_cancel₀ hR.ne']
  have hc : R⁻¹ • x ∈ sectorRear C := by
    intro y hy
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (hx y hy)
  let L := LinearMap.lsmul ℝ Plane R
  have hs : (squareEnds C : Set Plane) ⊆ L ⁻¹' convexHull ℝ (rearEndpoints C R) := by
    intro y hy
    apply subset_convexHull
    rw [← squareEnds_scaled C hR]
    exact Finset.mem_image.mpr ⟨y,hy,rfl⟩
  have h := convexHull_min hs ((convex_convexHull ℝ _).linear_preimage L)
    ((squareEnds_spec C).hull _ hc hu)
  change R • R⁻¹ • x ∈ convexHull ℝ (rearEndpoints C R) at h
  rwa [smul_inv_smul₀ hR.ne'] at h

/-- Nested sectors at the same radius, as in the second inclusion in Prices. -/
theorem rearEndpoints_nested {B C : ProperCone ℝ Plane} {R : ℝ} (hR : 0 < R)
    (hle : B ≤ C) : rearEndpoints C R ⊆ convexHull ℝ (rearEndpoints B R) := by
  rintro _ ⟨i,a,ha,t,ht,rfl⟩
  have hm : t ∈ sideAt C R i a := ht.elim (fun h => h.1) (fun h => h.1)
  refine rearEndpoints_hull hR (fun y hy => hm.2 y (hle hy)) ?_
  have h := abs_le.mpr hm.1
  fin_cases i <;> simp [squareRadius, sidePoint_apply, ha, max_eq_left h, max_eq_right h]

/-- For every positive radius the point on the opposite vertical
is common to all these convex hulls. -/
theorem rearEndpoints_vertical {C : ProperCone ℝ Plane} {R : ℝ} (hR : 0 < R)
    {y : Plane} (hy0 : y ≠ 0) (hy : ∀ z ∈ C, ‖z‖ = 1 → 0 ≤ ⟪z, y⟫) :
    (R / squareRadius y) • -y ∈ convexHull ℝ (rearEndpoints C R) := by
  have hp := squareRadius_pos hy0
  have hd := div_pos hR hp
  apply rearEndpoints_hull hR
  · apply mem_sectorRear.mpr
    intro z hz hu
    rw [real_inner_smul_right, inner_neg_right]
    exact mul_nonpos_of_nonneg_of_nonpos hd.le (neg_nonpos.mpr (hy z hz hu))
  · rw [squareRadius]
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, abs_mul,
      abs_neg, abs_of_pos hd, ← mul_max_of_nonneg _ _ hd.le]
    exact div_mul_cancel₀ _ hp.ne'

#print axioms sideSection_interval
#print axioms squareEnds_card
#print axioms rearEndpoints_vertical
#print axioms rearEndpoints_nested
#print axioms squareEnds_scaled
#print axioms rearEndpoints_hull

#print axioms squareEnds_spec
#print axioms exists_squareRear
#print axioms squareEnds_nonempty

end
end Erdos366.Prices.Cone
