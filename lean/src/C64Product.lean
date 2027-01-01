import OAI.NumberTheory.Beal.JetBounds.BoundedProbes

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {A : Type} [Finite A] [AddCommGroup A]
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem pi_measure (P : BProbe L I X) {D : Type} [Fintype D]
    (e : ∀ i, Y i ≃+ (D → X i)) :
    ((Probe.pi (fun _ : D => P.raw)).pull 0 (fun j => (e j).toAddMonoidHom)).cap 0 =
      Fintype.card D • P.raw.cap 0 := by
  have hp : Probe.tap 0 ≤ Probe.pi (fun _ : D => P.raw) :=
    Probe.le_iff.mpr (fun W z hz =>
      World.has_tap.mpr ⟨hz.typed, World.at_pi.mpr (fun i =>
        (World.has_tap.mp ((World.has_pi.mp hz i).mono P.floor)).2)⟩)
  rw [Probe.cap_pull_of_surjective _ _ hp (Eventually.of_forall (fun j => (e j).surjective)),
    Probe.cap_zero,Probe.cap_zero,Probe.len_pi,Finset.sum_const,Finset.card_univ]

end
end Erdos366.Columns
