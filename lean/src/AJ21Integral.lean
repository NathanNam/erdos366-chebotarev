import AI21Mass
import AI21Axes

namespace Erdos366.TwoBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.Cells Erdos366.Bands Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep

theorem integrate_shift {s : Set ℝ} (hs : IsBand s) {f : ℝ → ℝ} (hf : Continuous f)
    (a Q : ℝ) :
    IntegrableOn (fun u => (f u + u*a*Q) / u^2) s ∧
    (∫ u in s, (f u + u*a*Q) / u^2) =
      a * (Q * ∫ u in s, (1:ℝ) / u) + ∫ u in s, f u / u^2 := by
  have hl := ((linear_band hs).const_mul Q).const_mul a
  have hd := band_integrable hs _ hf
  have he (u : ℝ) (hu : u ∈ s) :
      (f u + u*a*Q) / u^2 = a * (Q * (1/u)) + f u / u^2 := by
    have hn := (hs.pos hu).ne'
    field_simp
    ring
  refine ⟨IntegrableOn.congr_fun (hl.add hd) (fun u hu => (he u hu).symm) hs.measurable,?_⟩
  rw [← integral_const_mul,← integral_const_mul,← integral_add hl hd]
  exact setIntegral_congr_fun hs.measurable he

end
end Erdos366.TwoBlocks
