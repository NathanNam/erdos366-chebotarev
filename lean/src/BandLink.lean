import BandCentered

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Filter Global366.PulsePNT
open scoped Topology

def HasBandLimit (d : Pulse M) (L : ℝ) : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    (∀ n, TableStep M (D n) (pulseTable d (X n))) →
    (∀ n, TableStep M (D n) (tableBit unitBand)) →
    Tendsto (fun n => tablePair M (D n) (pulseTable d (X n)) (tableBit unitBand)) atTop (𝓝 L)

theorem fixed_hasBandLimit (h : FixedTestAt M) (d : Pulse M) : HasBandLimit d 0 :=
  fun X D ht hl ha hb hd hw => h X D ht hl ha hb d hd unitBand (unitBand_grid M) hw

theorem band_convergence_iff (hM : M.Prime) (hm : 2 < M) (d : Pulse M)
    (hr : BandRestConverges d) :
    (∃ L : ℝ, HasBandLimit d L) ↔ ∃ C : ℝ, Tendsto constantPart atTop (𝓝 C) := by
  obtain ⟨R,hR⟩ := hr
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨2*L-R,?_⟩
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    let X := fun n => max 192 (x n)
    have hX : Tendsto X atTop atTop := tendsto_atTop_mono (fun n => le_max_right _ _) hx
    have hX' (n : ℕ) : 192 ≤ X n := le_max_left _ _
    obtain ⟨D,h0,h1,hd,_,hw,_⟩ := two_pulse_sequence hm d d X hX'

    have hp := hL X D hX hX' h0 h1 hd hw
    apply ((hp.const_mul 2).sub (hR X D hX hX' h0 h1 hd hw)).congr'
    filter_upwards [hx.eventually (eventually_ge_atTop 192)] with n hn
    have hs : 1 ≤ (D n).z (D n).N := by rw [h1]; linarith only [hX' n]
    rw [band_identity hM (D n) _ (h0 n) hs (hd n),add_sub_cancel_left,h1]
    exact congrArg constantPart (max_eq_right hn)
  · rintro ⟨C,hC⟩
    refine ⟨(R+C)/2,?_⟩
    intro X D ht hl h0 h1 hd hw
    have ha := hR X D ht hl h0 h1 hd hw
    apply ((ha.add (hC.comp ht)).div_const 2).congr'
    filter_upwards with n
    have hs : 1 ≤ (D n).z (D n).N := by rw [h1]; linarith only [hl n]
    simp only [Function.comp_apply]
    have hi := band_identity hM (D n) _ (h0 n) hs (hd n)
    rw [h1] at hi
    linarith only [hi]

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.fixed_hasBandLimit
#print axioms Reflection.band_convergence_iff
