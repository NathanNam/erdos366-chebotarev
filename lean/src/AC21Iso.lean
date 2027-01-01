import AC21Length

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

variable {b t f r}
  (h : Sequence f r) (hb : ∀ z ∈ I, temp z b ≤ temp z t)

include h hb in
theorem up {V : PD} (vl : Probe.tap b ≤ V) (vh : V ≤ Probe.tap t) :
    known S I b t r ≤ (Probe.tap t : PX).transfer (fun _ => f) V ∧
    ((Probe.tap t : PX).transfer (fun _ => f) V).pull b (fun _ => f) = V := by
  refine ⟨(Probe.le_transfer_iff _ _ _ vl).mpr ⟨below r hb,?_⟩,?_⟩
  · unfold known
    rwa [residue_pull b t f r h.zero]
  · rw [Probe.pull_transfer _ _ vl,full_pull b t f hb h.injective,inf_eq_left.mpr vh]

include h hb in
theorem down {A : PX} (ha : known S I b t r ≤ A) (ht : A ≤ Probe.tap t) :
    (Probe.tap t : PX).transfer (fun _ => f) (A.pull b (fun _ => f)) = A := by
  have hv := (Probe.pull_mono (fun _ => f) (a := b) ht).trans_eq
    (full_pull b t f hb h.injective)
  obtain ⟨hl,he⟩ := up h hb (Probe.tap_le_pull _ _ _) hv
  exact le_antisymm ((reflects h hb hl (Probe.transfer_le _ _ _) ha ht).mp he.le)
    ((reflects h hb ha ht hl (Probe.transfer_le _ _ _)).mp he.ge)

/-- Windows subgroup principle in the constant finite alphabet model.
The inverse is transfer from the full tap. -/
def interval (S : Series u) (h : Sequence f r) (hb : ∀ z ∈ I, temp z b ≤ temp z t) :
    Set.Icc (known S I b t r) (Probe.tap t : Probe S I (fun _ => X)) ≃o
      Set.Icc (Probe.tap b) (Probe.tap t : Probe S I (fun _ => D)) where
  toFun A := ⟨A.val.pull b (fun _ => f), Probe.tap_le_pull _ _ _,
    (Probe.pull_mono _ A.property.2).trans_eq (full_pull b t f hb h.injective)⟩
  invFun V := ⟨(Probe.tap t).transfer (fun _ => f) V.val,
    (up h hb V.property.1 V.property.2).1, Probe.transfer_le _ _ _⟩
  left_inv A := Subtype.ext (down h hb A.property.1 A.property.2)
  right_inv V := Subtype.ext (up h hb V.property.1 V.property.2).2
  map_rel_iff' {A B} := reflects h hb A.property.1 A.property.2 B.property.1 B.property.2

include h hb in
theorem pull_meet {A B : PX} (ha : known S I b t r ≤ A) (ha' : A ≤ Probe.tap t)
    (hc : known S I b t r ≤ B) (hc' : B ≤ Probe.tap t) :
    (A ⊓ B).pull b (fun _ => f) = A.pull b (fun _ => f) ⊓ B.pull b (fun _ => f) :=
  congrArg Subtype.val ((interval S h hb).map_inf ⟨A,ha,ha'⟩ ⟨B,hc,hc'⟩)

include h hb in
theorem residual {A : PX} (ha : known S I b t r ≤ A) (ht : A ≤ Probe.tap t) :
    A.cap b - (known S I b t r).cap b = (A.pull b (fun _ => f)).cap b := by
  rw [← capacity_gap h hb ha ht le_rfl (below r hb)]
  unfold known
  rw [residue_pull b t f r h.zero]
  simp only [Probe.cap,sub_self,sub_zero]

end
end Erdos366.Prefix
