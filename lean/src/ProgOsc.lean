import ProgWeights
import ProgAverage
import BandOscTail

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Global366.PulsePNT

variable {M b : ℕ} {s : ℕ → ℝ → Prop}

theorem osc_primitive (hl : 2 < M) (d : Pulse M) (b : ℕ) :
    BoundedPrimitive (labelOsc d b) (pulseDeviation d) :=
  ⟨pulseDeviation_nonneg hl d, fun a c _ _ => labelOsc_interval hl d b a c,
    fun a c _ _ => labelOsc_bound hl d b a c⟩

theorem osc_split (hm : M.Prime) (d : Pulse M) (s : ℕ → ℝ → Prop) (b : ℕ) :
    oscilland d s b = fun t =>
      upper M (tableBit s) b t * (1/t^2 * labelOsc d b t) -
      carrier t * (1/t^2 * labelOsc d b t) := by
  funext t
  rw [oscilland,upper_eq hm]
  ring

theorem osc_tail (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hg : TableStep M grid (tableBit s)) (hb : b ∈ Ico 1 M)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c) :
    IntegrableOn (oscilland d s b) (Set.Ico a c) ∧
      |∫ t in Set.Ico a c, oscilland d s b t| ≤ 8*growth*pulseDeviation d/a := by
  have hp := osc_primitive hl d b
  have hw := upper_bound hm hb hg
  have h1 := (hp.short hw ha hac).1
  have h2 := (hp.short carrier_bound ha hac).1
  rw [osc_split hm]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ico_of_le hac).mp (h1.sub h2),?_⟩
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hac,
    intervalIntegral.integral_sub h1 h2]
  refine (abs_sub _ _).trans ((add_le_add (hp.tail hw ha hac) (hp.tail carrier_bound ha hac)).trans_eq ?_)
  ring

theorem osc_limit (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hg : TableStep M grid (tableBit s)) (hb : b ∈ Ico 1 M) :
    ∃ L : ℝ, Tendsto (fun R : ℝ => ∫ v in Set.Ico (1:ℝ) R, oscilland d s b v) atTop (𝓝 L) := by
  have hp := osc_primitive hl d b
  have hw := upper_bound hm hb hg
  obtain ⟨A,hA⟩ := hp.weighted_limit hw
  obtain ⟨B,hB⟩ := hp.weighted_limit carrier_bound
  refine ⟨A-B,(hA.sub hB).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  rw [osc_split hm,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_sub (hp.short hw le_rfl hR).1 (hp.short carrier_bound le_rfl hR).1]

theorem centered_limit (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hg : TableStep M grid (tableBit s)) :
    (∀ R : ℝ, 1 ≤ R → IntegrableOn (centered d s) (Set.Ico 1 R)) ∧
    ∃ L : ℝ, Tendsto (fun R : ℝ => ∫ v in Set.Ico (1:ℝ) R, centered d s v) atTop (𝓝 L) :=
  center_avg d s (fun _ hb _ hR => (osc_tail hm hl d hg hb le_rfl hR).1)
    (fun _ hb => osc_limit hm hl d hg hb)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms osc_primitive
#print axioms osc_split
#print axioms osc_tail
#print axioms osc_limit
#print axioms centered_limit
