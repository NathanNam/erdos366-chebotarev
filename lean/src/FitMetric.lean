import FitLog
import FitGuard
import FitSquare
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}

variable (W : Family F)
def targetMetric : ℝ :=
  let e : ℝ := Module.finrank ℚ F
  let Δ := (n:ℝ) * Fixed.intervalR
  let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
  Δ * (Bsym - e * gram n) + (∑ k, R (d.scalar k) / e * B (d.scalar k)) +
    e * (∑' p, metricFlags W n p)

def centered (G : Padding d) (t : ℕ) : ℝ :=
  graphMain d G + Module.finrank ℚ F * (∑' p, graphFlags d W G p) -
    Real.log t * massSum d

theorem metric_gap [IsGalois ℚ F] (h : RealizesScale d A g) :
    Tendsto (fun t : ℕ => graphPrice d W (g t) - DMap.paid d W -
      (centered d W (g t) t - targetMetric d W)) atTop (𝓝 0) := by
  let L₀ := d.rows.logdet - correction d + Real.log d.Λ * massSum d
  have q : Tendsto (fun t : ℕ => scaledDet d (g t) + Real.log t * massSum d - L₀)
      atTop (𝓝 0) := by
    simpa only [L₀, sub_self] using (det_limit d h).sub_const L₀
  apply q.congr'
  filter_upwards with t
  unfold graphPrice DMap.paid centered targetMetric L₀ correction massSum
  rw [costs_split, frameFee_const]
  dsimp only
  ring

theorem fit_of_centered [IsGalois ℚ F] (h : RealizesScale d A g) (hn : 0 < n)
    (hm : Tendsto (fun t => centered d W (g t) t) atTop (𝓝 (targetMetric d W)))
    {ρ : ℝ} (hρ : 0 < ρ) : Fit d W ρ := by
  have h0 := (metric_gap d W h).add (hm.sub_const (targetMetric d W))
  simp only [sub_add_cancel, sub_self, add_zero] at h0
  have hpos : (0:ℝ) < ρ * (Module.finrank ℚ F * Orders.J n) :=
    mul_pos hρ (mul_pos (by exact_mod_cast Module.finrank_pos) (by unfold Orders.J; positivity))
  obtain ⟨t,ht⟩ := (h0.eventually (gt_mem_nhds hpos)).exists
  exact ⟨g t, by linarith⟩

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.metric_gap
#print axioms Erdos366.GraphFit.fit_of_centered
