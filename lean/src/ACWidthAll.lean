import ACWidth
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! Exact identification of the circle width in Prices with the Gaussian
width in the upstream library. The cap step holds pointwise on directions,
so agreement on pairs and triangles suffices. -/

namespace Erdos366.Prices
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical Real RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def normal (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

theorem projection_eq (x : Plane) (θ : ℝ) : ⟪x, normal θ⟫ = projection x θ := by
  simp [projection, PiLp.inner_apply, Fin.sum_univ_two, normal]

def suppDir (s : Finset Plane) (θ : ℝ) : ℝ := Flat.Cap.support s (normal θ)

theorem suppDir_eq {s : Finset Plane} (hs : s.Nonempty) (θ : ℝ) :
    suppDir s θ = s.sup' hs (fun x => projection x θ) := by
  simp only [suppDir, Flat.Cap.support, dite_eq_left hs, projection_eq]

theorem suppDir_continuous (s : Finset Plane) : Continuous (suppDir s) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show suppDir ∅ = (fun _ => 0) from funext fun _ => by simp [suppDir, Flat.Cap.support]]
    exact continuous_const
  · rw [show suppDir s = _ from funext (suppDir_eq hs)]
    exact Continuous.finset_sup'_apply _ (fun x _ => continuous_projection x)

theorem circleWidth_eq (s : Finset Plane) :
    circleWidth s = 1/2 * ∫ θ in (0:ℝ)..2*π, suppDir s θ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [circleWidth, suppDir, Flat.Cap.support]
  · simp only [circleWidth, dite_eq_left hs, suppDir_eq hs, projection]

theorem integral_suppDir (s : Finset Plane) :
    (∫ θ in (0:ℝ)..2*π, suppDir s θ) = 2 * circleWidth s := by
  rw [circleWidth_eq]
  ring

theorem integral_antipodal (s : Finset Plane) :
    (∫ θ in (0:ℝ)..2*π, suppDir s (θ+π)) = 2 * circleWidth s := by
  have hp : Function.Periodic (suppDir s) (2*π) := by
    intro θ
    simp only [suppDir, normal, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2*π),
      hp.intervalIntegral_add_eq _ 0, zero_add, integral_suppDir]

theorem triangle_identity (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) + (a+b+c) =
      max a b + max b c + max c a := by
  grind

theorem triangle_support (a b c : Plane) (θ : ℝ) :
    suppDir {a,b,c} θ + suppDir {a,b,c} (θ+π) +
      (projection a θ + projection b θ + projection c θ) =
      suppDir {a,b} θ + suppDir {b,c} θ + suppDir {c,a} θ := by
  have hm (x : Plane) : projection x (θ+π) = - projection x θ := by
    simp [projection, Real.cos_add_pi, Real.sin_add_pi, add_comm]
  simp only [suppDir, Flat.Cap.ins (Finset.insert_nonempty ..),
    Flat.Cap.ins (Finset.singleton_nonempty _), Flat.Cap.support_one, projection_eq, hm]
  exact triangle_identity ..

theorem circleWidth_triangle (a b c : Plane) :
    circleWidth {a,b,c} = perim3 a b c := by
  have h := congrArg (fun f : ℝ → ℝ => ∫ θ in (0:ℝ)..2*π, f θ)
    (funext (triangle_support a b c))
  have hi (s : Finset Plane) : IntervalIntegrable (suppDir s) MeasureTheory.volume 0 (2*π) :=
    (suppDir_continuous s).intervalIntegrable ..
  have hj (x : Plane) : IntervalIntegrable (projection x) MeasureTheory.volume 0 (2*π) :=
    (continuous_projection x).intervalIntegrable ..
  have hc : Continuous (fun θ => suppDir {a,b,c} (θ+π)) :=
    (suppDir_continuous _).comp (continuous_id.add continuous_const)
  have hk := hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (2*π)
  rw [intervalIntegral.integral_add ((hi _).add hk) (((hj a).add (hj b)).add (hj c)),
    intervalIntegral.integral_add (hi _) hk,
    intervalIntegral.integral_add ((hj a).add (hj b)) (hj c),
    intervalIntegral.integral_add (hj a) (hj b),
    intervalIntegral.integral_add ((hi _).add (hi _)) (hi _),
    intervalIntegral.integral_add (hi _) (hi _)] at h
  simp only [integral_suppDir, integral_antipodal, integral_projection, circleWidth_pair] at h
  unfold perim3
  linarith only [h]

variable {s : Finset Plane}

theorem circle_increment (k : Flat.Cap.Frame s) {t u : ℝ} (ht : k.start ≤ t)
    (hu : t < u) {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    circleWidth (k.stage u) - circleWidth (k.stage t) =
      perim3 (k.x t) b (k.x u) - dist (k.x t) b := by
  have hi (S : Finset Plane) : IntervalIntegrable (suppDir S) MeasureTheory.volume 0 (2*π) :=
    (suppDir_continuous S).intervalIntegrable ..
  rw [← circleWidth_triangle, ← circleWidth_pair]
  simp only [circleWidth_eq, ← mul_sub, ← intervalIntegral.integral_sub (hi _) (hi _)]
  exact congrArg _ (intervalIntegral.integral_congr fun θ _ => k.increment ht hu hb htb hub (normal θ))

/-- Transfer the cap increments to the whole segment. The finite cover
induction is adapted from Flat.Cap.Frame.chain in Flat/Geometry.lean,
using the increment for each width instead of constructing a chain. -/
theorem agree_stage (k : Flat.Cap.Frame s) {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b)
    (h : circleWidth (k.stage t) = Flat.width (k.stage t)) :
    circleWidth (k.stage r) = Flat.width (k.stage r) := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact h
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)
    have he := circle_increment k ht htu (hf hb) htb hub
    rw [← (k.step ht htu (hf hb) htb hub).exact_gain, h] at he
    refine ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_ (sub_left_inj.mp he)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)

/-- The circle support integral and the normalized Gaussian width agree
on every finite subset of the real plane, including the empty set. -/
theorem circleWidth_eq_flat (S : Finset Plane) : circleWidth S = Flat.width S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [circleWidth, Flat.width]
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image S norm hs
    rw [← Finset.insert_erase hz]
    rcases (S.erase z).eq_empty_or_nonempty with he|hne
    · rw [he]
      change circleWidth {z} = Flat.width {z}
      rw [circleWidth_singleton]
      simpa using (Flat.Cap.width_pair z z).symm
    obtain ⟨k, hk, e⟩ := Flat.Cap.frame hne (Finset.notMem_erase z S)
      (fun x hx => hm x (Finset.mem_of_mem_erase hx))
    have hstart : circleWidth (k.stage k.start) = Flat.width (k.stage k.start) := by
      rw [Flat.Cap.Frame.stage, Finset.insert_eq_of_mem k.contact]
      exact ih _ (Finset.erase_ssubset hz)
    simpa only [Flat.Cap.Frame.stage, e] using
      agree_stage k le_rfl hk.le (F := S.erase z) (by rfl) (fun u _ => k.cover u) hstart

end
end Erdos366.Prices
