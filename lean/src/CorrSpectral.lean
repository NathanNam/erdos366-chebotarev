import CorrFamily

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

open DirichletCharacter
def SpectralIdentity (M : ℕ) (X Y : Profile ℕ) : Prop :=
  totalArch M X Y = ∑ χ : DirichletCharacter ℂ M, archValue χ X Y

theorem transfer_iff {D : ℕ → Mesh} {x y : ℕ → Profile ℕ} {X Y : Profile ℕ}
    (h : ArchLimit M D x y X Y) :
    ArchTransfer (M:=M) D x y X Y ↔ SpectralIdentity M X Y := by
  constructor
  · intro k
    exact tendsto_nhds_unique h k
  · intro k
    unfold ArchTransfer
    rw [← show totalArch M X Y = _ from k]
    exact h

theorem two_iff (hm : 2 < M) :
    OnTwo M (ArchTransfer (M:=M)) ↔
      ∀ d e : Pulse M, SpectralIdentity M (fullPulse d) (fullPulse e) := by
  constructor
  · intro h d e
    let X := fun n : ℕ => (n:ℝ)+192
    have hl : ∀ n, 192 ≤ X n := fun n => le_add_of_nonneg_left (by positivity)
    have ht : Tendsto X atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    obtain ⟨D,h0,h1,hd,he,_,_⟩ := two_pulse_sequence hm d e X hl
    exact (transfer_iff (two_limit hm X D ht hl h0 h1 d hd e he)).mp
      (h X D ht hl h0 h1 d hd e he)
  · intro h X D ht hl h0 h1 d hd e he
    exact (transfer_iff (two_limit hm X D ht hl h0 h1 d hd e he)).mpr (h d e)

theorem fixed_iff (hm : 2 < M) :
    OnTest M (ArchTransfer (M:=M)) ↔
      ∀ (d : Pulse M) (s : ℕ → ℝ → Prop), TableStep M grid (tableBit s) →
        SpectralIdentity M (fullPulse d) (tableBit s) := by
  constructor
  · intro h d s hg
    let X := fun n : ℕ => (n:ℝ)+192
    have hl : ∀ n, 192 ≤ X n := fun n => le_add_of_nonneg_left (by positivity)
    have ht : Tendsto X atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    obtain ⟨D,h0,h1,hd,_,_,hs⟩ := two_pulse_sequence hm d d X hl
    exact (transfer_iff (fixed_limit hm X D ht hl h0 h1 d hd s hg (hs _ hg))).mp
      (h X D ht hl h0 h1 d hd s hg (hs _ hg))
  · intro h X D ht hl h0 h1 d hd s hg hs
    exact (transfer_iff (fixed_limit hm X D ht hl h0 h1 d hd s hg hs)).mpr (h d s hg)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms transfer_iff
#print axioms two_iff
#print axioms fixed_iff
