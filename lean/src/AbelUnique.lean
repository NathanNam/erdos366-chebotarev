import AbelBase
import Mathlib.Analysis.Complex.Convex

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Filter MeasureTheory Set Complex DirichletCharacter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- The two vertical half-strips are joined through both the upper and
the lower part, so removing just the point one does not disconnect the strip. -/
theorem strip_joined : IsPreconnected (strip ∩ {(1:ℂ)}ᶜ) := by
  have hs : Convex ℝ strip :=
    (convex_halfSpace_re_gt (1/4)).inter (convex_halfSpace_re_lt (3/2))
  let A := strip ∩ {s : ℂ | s.re < 1}
  let B := strip ∩ {s : ℂ | 0 < s.im}
  let C := strip ∩ {s : ℂ | s.im < 0}
  let D := strip ∩ {s : ℂ | 1 < s.re}
  have hA : IsPreconnected A := (hs.inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hB : IsPreconnected B := (hs.inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hC : IsPreconnected C := (hs.inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hD : IsPreconnected D := (hs.inter (convex_halfSpace_re_gt 1)).isPreconnected
  have hAB := IsPreconnected.union (1/2+I)
    (by norm_num [A,strip,div_ofNat_re,div_ofNat_im] : 1/2+I ∈ A)
    (by norm_num [B,strip,div_ofNat_re,div_ofNat_im] : 1/2+I ∈ B) hA hB
  have hABC := IsPreconnected.union (1/2-I)
    (Or.inl (by norm_num [A,strip,div_ofNat_re,div_ofNat_im]) : 1/2-I ∈ A ∪ B)
    (by norm_num [C,strip,div_ofNat_re,div_ofNat_im] : 1/2-I ∈ C) hAB hC
  have h := IsPreconnected.union (5/4+I)
    (Or.inl (Or.inr (by norm_num [B,strip,div_ofNat_re,div_ofNat_im])) : 5/4+I ∈ A ∪ B ∪ C)
    (by norm_num [D,strip,div_ofNat_re,div_ofNat_im] : 5/4+I ∈ D) hABC hD
  have he : A ∪ B ∪ C ∪ D = strip ∩ {(1:ℂ)}ᶜ := by
    ext z
    simp only [A,B,C,D,mem_union,mem_inter_iff,mem_ofPred_eq,mem_compl_iff,mem_singleton_iff,
      Complex.ext_iff,one_re,one_im]
    constructor
    · rintro (((⟨hz,ha⟩ | ⟨hz,ha⟩) | ⟨hz,ha⟩) | ⟨hz,ha⟩) <;>
        exact ⟨hz,by rintro ⟨h₁,h₂⟩; linarith⟩
    · rintro ⟨hz,hn⟩
      rcases lt_trichotomy z.re 1 with hr|hr|hr
      · exact Or.inl (.inl (.inl ⟨hz,hr⟩))
      · rcases lt_trichotomy z.im 0 with hi|hi|hi
        · exact Or.inl (.inr ⟨hz,hi⟩)
        · exact (hn ⟨hr,hi⟩).elim
        · exact Or.inl (.inl (.inr ⟨hz,hi⟩))
      · exact Or.inr ⟨hz,hr⟩
  rwa [he] at h

/-- Equality almost everywhere on the critical line determines both holomorphic
functions on the entire punctured strip. -/
theorem strip_ae_unique {F G : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F (strip ∩ {(1:ℂ)}ᶜ))
    (hg : AnalyticOnNhd ℂ G (strip ∩ {(1:ℂ)}ᶜ))
    (he : ∀ᵐ t : ℝ, F (center t) = G (center t)) :
    EqOn F G (strip ∩ {(1:ℂ)}ᶜ) := by
  have hc : Continuous center := by unfold center; fun_prop
  have hm (t : ℝ) : center t ∈ strip ∩ {(1:ℂ)}ᶜ := by
    refine ⟨by norm_num [center,strip],?_⟩
    change center t ≠ 1
    intro h
    have h' := congrArg Complex.re h
    norm_num [center] at h'
  have hall : F ∘ center = G ∘ center :=
    Measure.eq_of_ae_eq he (hf.continuousOn.comp_continuous hc hm)
      (hg.continuousOn.comp_continuous hc hm)
  have hlim : Tendsto center (𝓝[>] 0) (𝓝[≠] center 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change center t ≠ center 0
    intro h
    have h' := congrArg Complex.im h
    exact (mem_Ioi.mp ht).ne' (by simpa [center] using h')
  exact hf.eqOn_of_preconnected_of_frequently_eq hg strip_joined (hm 0)
    (hlim.frequently (Eventually.of_forall fun t => congrFun hall t).frequently)

/-- Clear the logarithmic derivative before continuing. This step needs
no zero-free assumption in the interior of the strip. -/
theorem strip_propagate {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K W : ℂ → ℂ} (hk : DifferentiableOn ℂ K strip) (hw : DifferentiableOn ℂ W strip)
    (he : ∀ᵐ t : ℝ, K (center t) = -(logDeriv (LFunction χ) (center t)) * W (center t))
    {z : ℂ} (h1 : 1 < z.re) (h2 : z.re < 3/2) :
    K z = -(logDeriv (LFunction χ) z) * W z := by
  let D := strip ∩ {(1:ℂ)}ᶜ
  have ho : IsOpen D := open_strip.inter isOpen_compl_singleton
  have hL : AnalyticOnNhd ℂ (LFunction χ) D :=
    DifferentiableOn.analyticOnNhd
      (fun u hu => (differentiableAt_LFunction χ u (.inl hu.2)).differentiableWithinAt) ho
  have ha : AnalyticOnNhd ℂ (fun u => K u * LFunction χ u) D :=
    fun u hu => (hk.analyticOnNhd open_strip u hu.1).mul (hL u hu)
  have hb : AnalyticOnNhd ℂ (fun u => -deriv (LFunction χ) u * W u) D :=
    fun u hu => (hL.deriv u hu).neg.mul (hw.analyticOnNhd open_strip u hu.1)
  have h : EqOn (fun u => K u * LFunction χ u) (fun u => -deriv (LFunction χ) u * W u) D := by
    apply strip_ae_unique ha hb
    filter_upwards [he,L_ae χ] with t ht hn
    change LFunction χ (center t) ≠ 0 at hn
    rw [ht,logDeriv_apply]
    field_simp
  have hn : z ≠ 1 := by intro e; simp [e] at h1
  have hne := χ.LFunction_ne_zero_of_one_le_re (.inr hn) h1.le
  apply mul_right_cancel₀ hne
  have hz : z ∈ D := ⟨⟨by linarith,h2⟩,hn⟩
  have hz' : K z * LFunction χ z = -deriv (LFunction χ) z * W z := h hz
  rw [hz',logDeriv_apply]
  field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms strip_joined
#print axioms strip_ae_unique
#print axioms strip_propagate
