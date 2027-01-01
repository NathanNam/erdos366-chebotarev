import A64Pair

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
open Erdos366.Action
variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
def correction (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) : BProbe L I Y where
  raw := P.raw.transfer f (Probe.tap 0)
  floor := (Probe.le_transfer_iff _ _ _ (a := 0) le_rfl).mpr
    ⟨P.floor,(Probe.pull_tap ..).le⟩
  bd := by
    obtain ⟨a,ha⟩ := P.bd
    exact ⟨a,(Probe.len_mono (Probe.transfer_le _ _ _)).trans ha⟩

theorem le_correction (Q P : BProbe L I Y) (f : ∀ i, X i →+ Y i) :
    Q ≤ correction P f ↔ Q ≤ P ∧ Q.pull f ≤ ⊥ :=
  Probe.le_transfer_iff _ _ _ (a := 0) le_rfl

theorem cap_correction (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) :
    (correction P f).cap = P.cap - (P.pull f).cap := by
  apply BProbe.scale_inj u I
  rw [map_sub,BProbe.scale_cap,BProbe.scale_cap,BProbe.scale_cap,BProbe.raw_pull]
  unfold correction
  dsimp only
  rw [Probe.len_transfer _ _ (a := 0) le_rfl,Probe.defect_of_ge (Probe.tap_le_pull _ _ _),
    Probe.len_tap_zero,sub_zero]


theorem two_costs (C : Coeff u S Y) (M : BProbe L I Y) (a b : S) (X T : ℝ)
    (hm : M.Stable) (hab : b*a ∈ ann C M)
    (ht : M.cap = T) (ha : (C.ker a M).cap ≤ X) (hb : (C.ker b M).cap ≤ T - X) :
    C.ker a M = C.star b M ∧ (C.ker a M).cap = X := by
  rw [mem_ann,C.star_mul] at hab
  have hle := C.le_ker.mpr ⟨C.star_le hm b,hab⟩
  have he := C.cap_add b M
  have hl : X ≤ (C.star b M).cap := by linarith
  have h := BProbe.eq_of_cap_le hle (ha.trans hl)
  exact ⟨h.symm,le_antisymm ha (h ▸ hl)⟩

end
end Erdos366.Cyclic
