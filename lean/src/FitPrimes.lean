import FitFlags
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

theorem flags_limit (hh : FlagFormula d) (h : UniformMetric d g)
    (hw : Wdata x y T) :
    Tendsto (fun t => ∑' p, graphFlags d T (g t) p) atTop (𝓝 (∑' p, metricFlags T n p)) := by
  obtain ⟨s,hs⟩ := hw.2
  have e (t : ℕ) : ∑' p, graphFlags d T (g t) p = ∑ p ∈ s, graphFlags d T (g t) p :=
    tsum_eq_sum (fun p h => by simp [graphFlags,hs p h])
  simp_rw [e]
  rw [metricFlags_eq, tsum_eq_sum (s:=s) (fun p h => by simp [flags,flagSum,hs p h])]
  unfold flags graphFlags
  exact tendsto_finsetSum s fun p _ => tendsto_finsetSum univ fun v _ =>
    (flags_one d hh h (T p v).f ((T p v).w * Real.log p.val)).const_mul v.place.weight

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.flag_limit
#print axioms Erdos366.GraphFit.cancel_shift
#print axioms Erdos366.GraphFit.flags_one
#print axioms Erdos366.GraphFit.flags_limit
