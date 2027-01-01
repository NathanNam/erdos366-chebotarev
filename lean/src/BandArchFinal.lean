import BandArchLimit
import BandArchBound

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace BandArch
variable {D E : Mesh} {i j M : ℕ}

def PairLimit (d : Pulse M) (a : ℕ) (L : ℝ) : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    (∀ n, TableStep M (D n) (pulseTable d (X n))) →
    (∀ n, TableStep M (D n) (tableBit unitBand)) →
    Tendsto (fun n =>
      let x := pulseTable d (X n)
      let y := tableGrid (D n) (tableBit unitBand) a
      mixed (D n) (tableGrid (D n) x a) y - mirror (D n) (tableGrid (D n) x (M-a)) y -
      mirror (D n) y (tableGrid (D n) x (M-a))) atTop (𝓝 L)

theorem pair_limit (hM : 2 < M) (d : Pulse M) (a : ℕ) :
    ∃ L : ℝ, a ∈ Ico 1 M → PairLimit d a L := by
  by_cases ha : a ∈ Ico 1 M
  · have hh : M-a ∈ Ico 1 M := by
      rw [mem_Ico] at ha ⊢
      omega
    obtain ⟨u,hu⟩ := edge_limit hM d ha direct_mono direct_lower
    obtain ⟨v,hv⟩ := edge_limit hM d hh far_mono far_lower
    refine ⟨u+v+v,?_⟩
    intro _ X D ht hx h₀ h₁ hd hw
    have hv' := hv X D ht hx h₀ h₁ hd
    apply (((hu X D ht hx h₀ h₁ hd).add hv').add hv').congr'
    filter_upwards with n
    exact (label_sum ha (h₀ n) (by rw [h₁]; linarith only [hx n]) (hw n) _).symm
  · exact ⟨0,fun h => (ha h).elim⟩

end BandArch

theorem tendsto_tableArch_unitBand {M : ℕ} (hM : 2 < M) (d : Pulse M) :
    ∃ L : ℝ, ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
      (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
      (∀ n, TableStep M (D n) (pulseTable d (X n))) →
      (∀ n, TableStep M (D n) (tableBit unitBand)) →
      Tendsto (fun n => tableArch M (D n) (pulseTable d (X n)) (tableBit unitBand)) atTop (𝓝 L) := by
  choose L h using BandArch.pair_limit hM d
  refine ⟨avg M L,?_⟩
  intro X D ht hx h₀ h₁ hd hw
  exact (tendsto_finsetSum (Ico 1 M) (fun a ha => h a ha X D ht hx h₀ h₁ hd hw)).div_const ((M:ℝ)-1)

namespace BandArch
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.tendsto_tableArch_unitBand

end BandArch
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.BandArch
#print axioms pair_limit
