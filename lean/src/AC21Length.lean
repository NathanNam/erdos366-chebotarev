import AC21Exact

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y D : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  [Finite D] [AddCommGroup D]
  (b t : Plane) (f : D →+ X) (r : X →+ Y)
local notation "Obs" => Probe S I
local notation "PX" => Probe S I (fun _ => X)
local notation "PD" => Probe S I (fun _ => D)
local notation "PY" => Probe S I (fun _ => Y)

/-- The image of the smaller alphabet is exactly the kernel of the residue. -/
structure Sequence (f : D →+ X) (r : X →+ Y) : Prop where
  injective : Function.Injective f
  onto : Function.Surjective r
  lift : ∀ y, r y = 0 → ∃ x, f x = y
  zero : ∀ x, r (f x) = 0

/-- The large alphabet retains a depth-t tap on the residue. -/
def known (S : Series u) (I : Sector) (b t : Plane) (r : X →+ Y) :=
  (Probe.tap t : Probe S I (fun _ => Y)).pull b (fun _ => r)

variable {b t f r}
  (h : Sequence f r) (hb : ∀ z ∈ I, temp z b ≤ temp z t)

theorem below (r : X →+ Y) (hb : ∀ z ∈ I, temp z b ≤ temp z t) :
    known S I b t r ≤ (Probe.tap t : PX) :=
  Probe.le_iff.mpr fun _ _ hy => World.has_pull.mpr
    ⟨hy.mono (Probe.tap_mono hb),hy.post_tap (fun _ => r)⟩

include h hb in
/-- The endpoint length gap equals the full length above the smaller
alphabet's floor. This step uses exactness, including surjectivity. -/
theorem end_gap :
    ((Probe.tap t : PX).pull b (fun _ => f)).len -
      ((known S I b t r).pull b (fun _ => f)).len =
    (Probe.tap t : PX).len - (known S I b t r).len := by
  unfold known
  rw [residue_pull b t f r h.zero,← kernel_tap b t f r hb h.onto h.lift h.zero,
    Probe.len_transfer _ _ (a := b) le_rfl,sub_sub_cancel,
    Probe.defect_of_ge (Probe.tap_le_pull _ _ _)]

include h hb in
theorem same_defect {A B : PX} (ha : known S I b t r ≤ A) (ha' : A ≤ Probe.tap t)
    (hc : known S I b t r ≤ B) (hc' : B ≤ Probe.tap t) :
    (A.pull b (fun _ => f)).defect (B.pull b (fun _ => f)) = A.defect B :=
  Probe.defect_pull_interval _ _ _ (end_gap h hb) ha ha' hc hc'

include h hb in
theorem reflects {A B : PX} (ha : known S I b t r ≤ A) (ha' : A ≤ Probe.tap t)
    (hc : known S I b t r ≤ B) (hc' : B ≤ Probe.tap t) :
    A.pull b (fun _ => f) ≤ B.pull b (fun _ => f) ↔ A ≤ B := by
  rw [← Probe.defect_eq_zero,same_defect h hb ha ha' hc hc',Probe.defect_eq_zero]

include h hb in
theorem capacity_gap {A B : PX} (ha : known S I b t r ≤ A) (ha' : A ≤ Probe.tap t)
    (hc : known S I b t r ≤ B) (hc' : B ≤ Probe.tap t) :
    (A.pull b (fun _ => f)).cap b - (B.pull b (fun _ => f)).cap b =
    A.cap b - B.cap b := by
  have diff (Q : PX) (h₁ : known S I b t r ≤ Q) (h₂ : Q ≤ Probe.tap t) :
      (Q.pull b (fun _ => f)).len - ((known S I b t r).pull b (fun _ => f)).len =
        Q.len - (known S I b t r).len := by
    have he := same_defect h hb h₁ h₂ le_rfl (below r hb)
    rwa [Probe.defect_of_ge (Probe.pull_mono _ h₁),Probe.defect_of_ge h₁] at he
  simp only [Probe.cap,sub_sub_sub_cancel_right]
  exact (sub_sub_sub_cancel_right _ _ _).symm.trans
    ((congrArg₂ (· - ·) (diff A ha ha') (diff B hc hc')).trans (sub_sub_sub_cancel_right _ _ _))

end
end Erdos366.Prefix
