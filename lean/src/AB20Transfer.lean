import AB20Naturality

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  (b t : Plane) (f : X →+ X) (r : X →+ Y)

omit [Finite X] [Finite Y] in
/-- If the image is exactly the kernel of a surjection, split every
input into a lifted residue and a term in the image. The lifts need
not be additive. -/
theorem split_lifts (hr : Function.Surjective r)
    (hk : ∀ y, r y = 0 → ∃ x, f x = y) :
    ∃ (h : X → X) (k : Y → X), ∀ y, y - f (h y) = k (r y) := by
  choose k he using hr
  have hh : ∀ y, ∃ x, f x = y - k (r y) := fun y => hk _ (by rw [map_sub,he,sub_self])
  choose h h' using hh
  exact ⟨h,k,fun y => by rw [h',sub_sub_cancel]⟩

/-- A full tap with the image removed is a tap on the residue at the
original top. This is an equality of probes, before taking capacity. -/
theorem exact_tap (hb : ∀ z ∈ I, temp z b ≤ temp z t) (hr : Function.Surjective r)
    (hk : ∀ y, r y = 0 → ∃ x, f x = y) (hz : ∀ x, r (f x) = 0) :
    (Probe.tap t : Probe S I (fun _ => X)).transfer (fun _ => f) (Probe.tap b) =
      (Probe.tap t : Probe S I (fun _ => Y)).pull b (fun _ => r) := by
  obtain ⟨h,k,he⟩ := split_lifts f r hr hk
  refine le_antisymm ?_ ((Probe.le_transfer_iff _ _ _ (a := b) le_rfl).mpr ⟨?_,?_⟩)
  · refine Probe.le_iff.mpr fun W y hy => ?_
    obtain ⟨hb,ht⟩ := World.has_pull.mp hy
    refine World.has_transfer.mpr ⟨_,hb.post_tap (fun _ => h),?_⟩
    exact (ht.post_tap (fun _ => k)).congr
      (Eventually.of_forall fun i => funext fun w => (he (y i w)).symm)
  · exact Probe.le_iff.mpr fun W y hy => World.has_pull.mpr
      ⟨hy.mono (Probe.tap_mono hb),hy.post_tap (fun _ => r)⟩
  · refine Probe.le_iff.mpr fun W x hx => World.has_pull.mpr ⟨hx,World.has_pull.mpr
      ⟨hx.post_tap (fun _ => f),?_⟩⟩
    exact World.has_zero.congr (Eventually.of_forall fun i => funext fun w => (hz (x i w)).symm)

/-- Restricting to a subprobe of the full tap turns the removed
information into its meet with the residue observation. -/
theorem prefix_formula (J : Probe S I (fun _ => X)) (ht : J ≤ Probe.tap t)
    (hb : ∀ z ∈ I, temp z b ≤ temp z t) (hr : Function.Surjective r)
    (hk : ∀ y, r y = 0 → ∃ x, f x = y) (hz : ∀ x, r (f x) = 0) :
    (J ⊓ (Probe.tap t : Probe S I (fun _ => Y)).pull b (fun _ => r)).cap b =
      J.cap b - (J.pull b (fun _ => f)).cap b := by
  rw [← exact_tap b t f r hb hr hk hz]
  have he : J ⊓ (Probe.tap t).transfer (fun _ => f) (Probe.tap b) =
      J.transfer (fun _ => f) (Probe.tap b) := by
    apply eq_of_forall_le_iff
    intro Q
    rw [le_inf_iff,Probe.le_transfer_iff _ _ _ (a := b) le_rfl,
      Probe.le_transfer_iff _ _ _ (a := b) le_rfl]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.trans ht,h.2⟩⟩
  rw [he,Probe.cap,Probe.len_transfer _ _ (a := b) le_rfl,
    Probe.defect_tap_right (Probe.tap_le_pull _ _ _),sub_right_comm]
  rfl

end
end Erdos366.Scalar
