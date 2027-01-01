import PulsePNTBand
import PulseMeshAvg
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter MeasureTheory Global366.PulsePNT
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

/-- Exact separation of the mean term for any mesh-supported table. -/
theorem band_identity (hM : M.Prime) (D : Mesh) (X : Profile ℕ)
    (h : D.z 0 = 1) (hX : 1 ≤ D.z D.N) (hx : TableStep M D X) :
    2 * tablePair M D X (tableBit unitBand) =
      bandRest M D X + constantPart (D.z D.N) := by
  have he := integral_split hX (fun v => avg M (tableSample X v))
    (tableB_avg_integrable h hx) (unit_contact_integrable hM h hx)
  rw [← tableB_avg h hx, ← unit_contact hM h hx] at he
  rw [tablePair,unit_R hM,bandRest]
  linear_combination he

theorem pnt_of_fixed (hM : M.Prime) (hb : 2 < M) (h : FixedTestAt M)
    (d : Pulse M) (hr : BandRestConverges d) : PNT :=
  pnt_of_fixed_aux hb h d hr (band_identity hM)

/-- The remaining input concerns only the residual for an explicit pulse
at arbitrarily large primes. -/
theorem pnt_of_fixed_limits (h : FixedTestLimits)
    (hr : ∀ b : ℕ, ∃ M : ℕ, b ≤ M ∧ M.Prime ∧
      ∃ hb : 2 < M, BandRestConverges (bandPulse hb)) : PNT := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨M,hm,hM,hm',hr'⟩ := hr b
  exact pnt_of_fixed hM hm' (hb M hm hM) _ hr'


end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms band_identity
#print axioms pnt_of_fixed
#print axioms pnt_of_fixed_limits
