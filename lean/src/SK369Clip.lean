import SK369Offset

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1600000
variable {j l h : ℕ}

theorem rises369 (he : Even n) (hl : l ≤ h) (i : Fin (n+1))
    (h₀ : ∃ u : Freq, (traceSpec u).clip n l l i ≠ (traceSpec u).clip n l h i) :
    n/2 + l < i.val ∧ ∀ u : Freq,
      (traceSpec u).clip n l l i = (traceSpec u).ceiling n l := by
  have h₁ : n/2 + l < i.val := by
    by_contra! hle
    obtain ⟨u,hu⟩ := h₀
    let p := traceSpec u
    have ha := (upper369 p he rfl i l).1 hle
    have hb : p.ceiling n l ≤ p.ceiling n h := Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _
    apply hu
    exact congrArg (max (p.bottom n l))
      ((min_eq_right ha).trans (min_eq_right (ha.trans hb)).symm)
  refine ⟨h₁,?_⟩
  intro u
  have h₂ := (upper369 (traceSpec u) he rfl i l).2 h₁.le
  unfold Spec.clip
  rw [min_eq_left h₂,max_eq_right]
  unfold Spec.bottom Spec.ceiling
  omega

theorem falls369 (he : Even n) (hl : l ≤ h) (i : Fin (n+1))
    (h₀ : ∃ u : Freq, (traceSpec u).clip n l h i ≠ (traceSpec u).clip n h h i) :
    i.val + l < n/2 ∧ ∀ u : Freq,
      (traceSpec u).clip n l h i = (traceSpec u).bottom n l := by
  have h₁ : i.val + l < n/2 := by
    by_contra! hle
    obtain ⟨u,hu⟩ := h₀
    let p := traceSpec u
    have ha := (lower369 p he rfl i l).1 hle
    have hb : p.bottom n h ≤ p.bottom n l := Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hl) _
    have hc : p.bottom n l ≤ p.ceiling n h := by unfold Spec.bottom Spec.ceiling; omega
    have hm := le_min hc ha
    apply hu
    exact (max_eq_right hm).trans (max_eq_right (hb.trans hm)).symm
  refine ⟨h₁,?_⟩
  intro u
  have h₂ := (lower369 (traceSpec u) he rfl i l).2 h₁.le
  exact max_eq_left ((min_le_right _ _).trans h₂)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rises369
#print axioms Erdos366.Skeleton.Neutral.falls369
