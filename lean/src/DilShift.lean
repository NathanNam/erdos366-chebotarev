import DilJet
import DilContour
import DilEdges

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Complex (I)
variable {M : ℕ} [NeZero M]

theorem strip_component (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))
    {η : ℝ} (he : 0 < η) {H : ℂ → ℂ} (h : StripData χ d s η H) :
    (vertical (9/8) (rightProduct χ d s) η).re - (leftTerm χ d s η).re =
      if χ = 1 then poleCost d s η else 0 := by
  have hR := right_int_line hm hl χ d s hg (b:=9/8) (by norm_num) (by norm_num) he
  have hL := left_int_line hm hl χ d s hg he
  refine compare_vertical h.hol h.top h.bottom (strip_jet hm hl χ d s hg h) hR hL ?_ ?_
  · filter_upwards with t
    exact h.right _ (by norm_num) (by norm_num)
  · simpa only [center,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using h.left

theorem strip_sum (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))
    {η : ℝ} (he : 0 < η)
    (h : ∀ χ : DirichletCharacter ℂ M, ∃ H, StripData χ d s η H) :
    shiftDefect (9/8) d s η = 0 := by
  rw [shiftDefect,rightLine,leftLine,Complex.re_sum,← sum_sub_distrib,sub_eq_zero]
  have hh := sum_congr (s₁:=univ) rfl (fun χ _ =>
    strip_component hm hl χ d s hg he (h χ).choose_spec)
  exact hh.trans (by simp)

def StripExtension (M : ℕ) [NeZero M] : Prop :=
  ∀ (d : Pulse M) (s : ℕ → ℝ → Prop), TableStep M grid (tableBit s) →
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ χ : DirichletCharacter ℂ M, ∃ H, StripData χ d s η H

theorem fixed_of_strip (hm : M.Prime) (hl : 2 < M) (h : StripExtension M) :
    FixedIdentity M := by
  intro d s hg
  have ht := shift_limit hm hl d s hg (b:=9/8) (by norm_num) (by norm_num)
  have hz : Tendsto (shiftDefect (9/8) d s) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,h d s hg] with η he ha
    exact (strip_sum hm hl d s hg he ha).symm
  linarith [tendsto_nhds_unique ht hz]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms strip_component
#print axioms strip_sum
#print axioms StripExtension
#print axioms fixed_of_strip
