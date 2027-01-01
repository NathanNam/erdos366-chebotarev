import AB20Transfer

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

omit [Finite D] [Finite X] [Finite Y] in
/-- If the image is exactly the kernel of a surjection, split every
input into a lifted residue and a term in the image. The lifts need
not be additive. -/
theorem split_input (hr : Function.Surjective r)
    (hk : ∀ y, r y = 0 → ∃ x, f x = y) :
    ∃ (h : X → D) (k : Y → X), ∀ y, y - f (h y) = k (r y) := by
  choose k he using hr
  have hh : ∀ y, ∃ x, f x = y - k (r y) := fun y => hk _ (by rw [map_sub,he,sub_self])
  choose h h' using hh
  exact ⟨h,k,fun y => by rw [h',sub_sub_cancel]⟩

/-- A full tap with the image removed is a tap on the residue at the
original top. This is an equality of probes, before taking capacity. -/
theorem kernel_tap (hb : ∀ z ∈ I, temp z b ≤ temp z t) (hr : Function.Surjective r)
    (hk : ∀ y, r y = 0 → ∃ x, f x = y) (hz : ∀ x, r (f x) = 0) :
    (Probe.tap t : Probe S I (fun _ => X)).transfer (fun _ => f) (Probe.tap b) =
      (Probe.tap t : Probe S I (fun _ => Y)).pull b (fun _ => r) := by
  obtain ⟨h,k,he⟩ := split_input f r hr hk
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


/-- Pull of a full tap under an injection is the same full tap on the
smaller group. A possibly nonadditive left inverse suffices. -/
theorem full_pull (hb : ∀ z ∈ I, temp z b ≤ temp z t) (hf : Function.Injective f) :
    (Probe.tap t : Obs (fun _ => X)).pull b (fun _ => f) = Probe.tap t := by
  refine le_antisymm (Probe.le_iff.mpr fun W y hy =>
    World.has_pull.mpr ⟨hy.mono (Probe.tap_mono hb),hy.post_tap (fun _ => f)⟩) ?_
  refine Probe.le_iff.mpr fun W y hy => ?_
  exact ((World.has_pull.mp hy).2.post_tap (fun _ => Function.invFun f)).congr
    (Eventually.of_forall fun i => funext fun w => Function.leftInverse_invFun hf (y i w))

/-- Restriction along an injection completely kills a residue tap
whenever its image is in the kernel. -/
theorem residue_pull (hz : ∀ x, r (f x) = 0) :
    ((Probe.tap t : Obs (fun _ => Y)).pull b (fun _ => r)).pull b (fun _ => f) =
      Probe.tap b := by
  refine le_antisymm ?_ (Probe.tap_le_pull _ _ _)
  refine Probe.le_iff.mpr fun W x hx => World.has_pull.mpr ⟨hx,World.has_pull.mpr
      ⟨hx.post_tap (fun _ => f),?_⟩⟩
  exact World.has_zero.congr (Eventually.of_forall fun i => funext fun w => (hz (x i w)).symm)

end
end Erdos366.Prefix
