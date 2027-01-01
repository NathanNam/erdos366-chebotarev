import DilBalance
import Mathlib.Analysis.Complex.RemovableSingularity

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Complex (I)
variable {M : ℕ} [NeZero M]

def strip : Set ℂ := {z | 1/4 < z.re ∧ z.re < 3/2}
def remainderWave (H : ℂ → ℂ) := dslope (dslope H 1) 1
def edgeWave (F : ℂ → ℂ) (T : ℝ) :=
  ∫ x in (1/2:ℝ)..(9/8:ℝ), F ((x:ℂ)+(T:ℂ)*I)

structure StripData (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (η : ℝ) (H : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ H strip
  right : ∀ z : ℂ, 1 < z.re → z.re < 3/2 →
    H z / (z-1)^2 = Complex.exp (η*z^2) * rightProduct χ d s z
  left : ∀ᵐ t : ℝ, H (center t) / (center t - 1)^2 =
    Complex.exp ((η:ℂ)*(center t)^2) * leftFactor χ d s t
  top : Tendsto (edgeWave (remainderWave H)) atTop (𝓝 0)
  bottom : Tendsto (edgeWave (remainderWave H)) atBot (𝓝 0)

theorem open_strip : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem one_strip : (1:ℂ) ∈ strip := by norm_num [strip]

theorem remainder_formula (H : ℂ → ℂ) {z : ℂ} (hz : z ≠ 1) :
    remainderWave H z = H z / (z-1)^2 - (H 1 / (z-1)^2 + deriv H 1 / (z-1)) := by
  have hn := sub_ne_zero.mpr hz
  rw [remainderWave,dslope_of_ne _ hz,slope_def_field,dslope_same,
    dslope_of_ne _ hz,slope_def_field]
  field_simp
  ring

theorem remainder_diff {H : ℂ → ℂ} (h : DifferentiableOn ℂ H strip) (z : ℂ)
    (ha : 1/2 ≤ z.re) (hb : z.re ≤ 9/8) : DifferentiableAt ℂ (remainderWave H) z := by
  have ho := open_strip.mem_nhds one_strip
  have hd := (Complex.differentiableOn_dslope ho).mpr
    ((Complex.differentiableOn_dslope ho).mpr h)
  exact hd.differentiableAt (open_strip.mem_nhds (show z ∈ strip from
    ⟨by linarith,by linarith⟩))

theorem strip_unique {H K : ℂ → ℂ} (hh : _root_.AnalyticAt ℂ H 1)
    (hk : _root_.AnalyticAt ℂ K 1)
    (he : ∀ z : ℂ, 1 < z.re → z.re < 3/2 → H z = K z) :
    H =ᶠ[𝓝 1] K := by
  apply (hh.frequently_eq_iff_eventually_eq hk).mp
  intro hn
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x:=(1:ℝ)) (s:=Set.Ioi 1)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (show (x:ℂ) ≠ 1 by exact_mod_cast (Set.mem_Ioi.mp hx).ne')
  have hh' : ∀ᶠ x : ℝ in 𝓝[>] 1, False := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (1:ℝ)<3/2)),ht.eventually hn] with x hx hx' hne
    exact hne (he (x:ℂ) hx hx')
  exact hh'.exists.choose_spec

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms strip
#print axioms remainderWave
#print axioms edgeWave
#print axioms StripData
#print axioms open_strip
#print axioms one_strip
#print axioms remainder_formula
#print axioms remainder_diff
#print axioms strip_unique
