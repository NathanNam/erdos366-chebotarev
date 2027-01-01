import C5Bounds

namespace Erdos366.Prices.Cone
open Erdos366.Prices.Body OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K I D A B Z : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem width_dilate {s : Finset Plane} (hs : s.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    circleWidth (s.image (fun x => r • x)) = r * circleWidth s := by
  have hs' := hs.image (fun x => r • x)
  unfold circleWidth
  rw [dite_eq_left hs', dite_eq_left hs, mul_left_comm r, ← intervalIntegral.integral_const_mul r]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change (s.image (fun x => r • x)).sup' hs' (fun x => projection x θ) =
    r * s.sup' hs (fun x => projection x θ)
  have e (x : Plane) : projection (r • x) θ = r * projection x θ := by
    simp only [projection, PiLp.smul_apply, smul_eq_mul]
    ring
  apply le_antisymm
  · refine Finset.sup'_le _ _ ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [e]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x => projection x θ) hx) hr
  · obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hs (fun x => projection x θ)
    rw [he, ← e]
    exact Finset.le_sup' (fun x => projection x θ) (Finset.mem_image_of_mem _ hx)


variable [Fintype I] (X J : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (J i)]

omit [∀ i, Nonempty (X i)] [∀ i, Nonempty (J i)] in
theorem base_scale (z : ∀ i, J i → Plane) {r : ℝ} (hr : 0 ≤ r) :
    baseCost X J (r • z) 0 = r * baseCost X J z 0 := by
  unfold baseCost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_assoc, ← width_dilate (Finset.insert_nonempty _ _) hr]
  simp only [Finset.image_insert, smul_zero, Finset.image_image, Function.comp_def, Pi.smul_apply]
  rfl

/-- A convex function bounded above along a ray cannot increase there. -/
theorem no_rise {f : ℝ → ℝ} (h : ConvexOn ℝ Set.univ f)
    (u : ℝ) {x y : ℝ} (hxy : x ≤ y) (hu : ∀ t ≥ y, f t ≤ u) : f y ≤ f x := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  by_contra! hr
  let d := (f y - f x) / (y - x)
  have hd : 0 < d := div_pos (sub_pos.mpr hr) (sub_pos.mpr hxy)
  let z := y + (u - f y + 1) / d
  have hz : y < z := lt_add_of_pos_right _ (div_pos (by linarith [hu y le_rfl]) hd)
  have hm : d ≤ (f z - f y) / (z-y) :=
    h.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hxy hz
  have e : d * (z-y) = u - f y + 1 := by
    rw [show z - y = (u - f y + 1) / d by dsimp [z]; ring, mul_div_cancel₀ _ hd.ne']
  linarith [(le_div_iff₀ (sub_pos.mpr hz)).mp hm, hu z hz.le]

theorem ray_limit {f : ℝ → ℝ} (h : ConvexOn ℝ Set.univ f)
    {l u : ℝ} (hb : ∀ t ≥ 0, l ≤ f t ∧ f t ≤ u) :
    AntitoneOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 (⨅ t : ℝ, f (max t 0))) := by
  have ht : AntitoneOn f (Set.Ici 0) := by
    intro a _ b hb' hab
    exact no_rise h u hab fun t htb => (hb t (le_trans hb' htb)).2
  have ha : Antitone (fun t => f (max t 0)) :=
    fun x y hxy => ht (Set.mem_Ici.mpr (le_max_right x 0)) (Set.mem_Ici.mpr (le_max_right y 0)) (max_le_max hxy le_rfl)
  refine ⟨ht, (tendsto_atTop_ciInf ha ⟨l, Set.forall_mem_range.mpr
    (fun t => (hb _ (le_max_right t 0)).1)⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
  exact congrArg f (max_eq_left ht')

end
end Erdos366.Prices.Cone
