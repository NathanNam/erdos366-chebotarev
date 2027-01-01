import PulseMeshAt
import PulsePNTOscillation
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter MeasureTheory Global366.PulsePNT
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

/-- Only the archimedean term, an absolutely convergent mass term, and
the centered pulse against the von Mangoldt discrepancy. -/
def bandRest (M : ℕ) (D : Mesh) (X : Profile ℕ) : ℝ :=
  tableArch M D X (tableBit unitBand) + tableB M (tableBit unitBand) * tableR M X +
    PulsePNT.oscillation (fun v => avg M (tableSample X v)) (D.z D.N)

def BandRestConverges (d : Pulse M) : Prop :=
  ∃ L : ℝ, ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    (∀ n, TableStep M (D n) (pulseTable d (X n))) →
    (∀ n, TableStep M (D n) (tableBit unitBand)) →
    Tendsto (fun n => bandRest M (D n) (pulseTable d (X n))) atTop (𝓝 L)

/-- A single pulse and the band shared by all labels suffice. -/
theorem pnt_of_fixed_aux (hM : 2 < M) (h : FixedTestAt M)
    (d : Pulse M) (hr : BandRestConverges d)
    (he : ∀ (D : Mesh) (Y : Profile ℕ), D.z 0 = 1 → 1 ≤ D.z D.N → TableStep M D Y →
      2 * tablePair M D Y (tableBit unitBand) = bandRest M D Y + constantPart (D.z D.N)) :
    PNT := by
  obtain ⟨L,hl⟩ := hr
  apply pnt_of_mean (L := 2 * 0 - L)
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  let X := fun n => max 192 (x n)
  have hX : Tendsto X atTop atTop := tendsto_atTop_mono (fun n => le_max_right _ _) hx
  have hX' (n : ℕ) : 192 ≤ X n := le_max_left _ _
  obtain ⟨D,h0,h1,hd,hw,hp⟩ := fixedAt_unitBand hM h d X hX hX'
  apply ((hp.const_mul 2).sub (hl X D hX hX' h0 h1 hd hw)).congr'
  filter_upwards [hx.eventually (eventually_ge_atTop 192)] with n hn
  have hs : 1 ≤ (D n).z (D n).N := by rw [h1]; linarith only [hX' n]
  rw [he (D n) _ (h0 n) hs (hd n),add_sub_cancel_left,h1]
  exact congrArg constantPart (max_eq_right hn)


end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms bandRest
#print axioms BandRestConverges
#print axioms pnt_of_fixed_aux
