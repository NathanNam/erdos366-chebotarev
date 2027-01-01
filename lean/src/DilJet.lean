import DilPole
import DilOff
import DilStrip

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M] {η : ℝ} {H : ℂ → ℂ}

theorem strip_jet (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))
    (h : StripData χ d s η H) :
    deriv H 1 = (↑(if χ = 1 then poleCost d s η else (0:ℝ)):ℂ) := by
  have han := h.hol.analyticOnNhd open_strip 1 one_strip
  split
  · subst χ
    obtain ⟨ha,hd⟩ := principal_top_jet hm hl d s hg η
    have he : H =ᶠ[𝓝 1] principalTop d s η := by
      apply strip_unique han ha
      intro z h1 h2
      have hn : z-1 ≠ 0 := sub_ne_zero.mpr (by intro eq; simp [eq] at h1)
      exact (div_left_inj' (pow_ne_zero 2 hn)).mp
        ((h.right z h1 h2).trans (principal_top_eq hm hl d s η h1 (by linarith)))
    exact (hd.congr_of_eventuallyEq he).deriv
  · rename_i hn
    obtain ⟨ha,hw⟩ := off_product_at_one hm hl χ hn d s hg η
    have ha' : _root_.AnalyticAt ℂ (fun z : ℂ => (z-1)^2 * offProduct χ d s η z) 1 :=
      (((analyticAt_id.sub analyticAt_const).pow 2).mul ha)
    have he : H =ᶠ[𝓝 1] (fun z : ℂ => (z-1)^2 * offProduct χ d s η z) := by
      apply strip_unique han ha'
      intro z h1 h2
      have hne : z-1 ≠ 0 := sub_ne_zero.mpr (by intro eq; simp [eq] at h1)
      rw [mul_comm]
      exact (div_eq_iff (pow_ne_zero 2 hne)).mp
        ((h.right z h1 h2).trans (hw z h1 (by linarith)))
    have hd := ((((hasDerivAt_id' (1:ℂ)).sub_const 1).pow 2).mul
      ha.differentiableAt.hasDerivAt).congr_of_eventuallyEq he
    simpa using hd.deriv

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms strip_jet
