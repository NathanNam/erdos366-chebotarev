import C64Drops

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]

def kernel (P : BProbe L I X) (z : ∀ i, X i) : BProbe L I X where
  raw := P.raw.transfer (mult z) (Probe.tap 0)
  floor := (Probe.le_transfer_iff _ _ _ (a := 0) le_rfl).mpr
    ⟨P.floor,(Probe.pull_tap ..).le⟩
  bd := by
    obtain ⟨a,ha⟩ := P.bd
    exact ⟨a,(Probe.len_mono (Probe.transfer_le _ _ _)).trans ha⟩

theorem le_kernel (Q P : BProbe L I X) (z : ∀ i, X i) :
    Q ≤ kernel P z ↔ Q ≤ P ∧ Q.pull (mult z) ≤ ⊥ :=
  Probe.le_transfer_iff _ _ _ (a := 0) le_rfl

theorem cap_kernel (P : BProbe L I X) (z : ∀ i, X i) :
    (kernel P z).cap = P.cap - (P.pull (mult z)).cap := by
  apply BProbe.scale_inj u I
  rw [map_sub,BProbe.scale_cap,BProbe.scale_cap,BProbe.scale_cap,BProbe.raw_pull]
  unfold kernel
  dsimp only
  rw [Probe.len_transfer _ _ (a := 0) le_rfl,Probe.defect_of_ge (Probe.tap_le_pull _ _ _),
    Probe.len_tap_zero,sub_zero]

theorem kernel_eq (Q P : BProbe L I X) (z : ∀ i, X i) (hq : Q ≤ P)
    (hz : Q.pull (mult z) ≤ ⊥) (hc : P.cap - (P.pull (mult z)).cap = Q.cap) :
    kernel P z = Q :=
  (BProbe.eq_of_cap_le ((le_kernel ..).mpr ⟨hq,hz⟩)
    (by rw [cap_kernel,hc])).symm

end
end Erdos366.Columns
