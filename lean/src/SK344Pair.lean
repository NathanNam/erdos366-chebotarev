import SK343Site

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Station
variable {M j k Z : ℕ} (T : Slots E M)

omit [IsGalois ℚ E] in
theorem swap344 (g x : Aut E) :
    T.label (Equiv.swap (anchor343 T g) g x) = T.label x := by
  by_cases h : x = anchor343 T g
  · rw [h,Equiv.swap_apply_left,label343]
  by_cases h' : x = g
  · rw [h',Equiv.swap_apply_right,label343]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

omit [IsGalois ℚ E] in
theorem double344 (g p : Aut E) (hd : T.label p ≠ T.label g) :
    ∃ e : Equiv.Perm (Aut E), (∀ h, T.label (e h) = T.label h) ∧
      e (anchor343 T g) = g ∧ e (anchor343 T p) = p := by
  let e := (Equiv.swap (anchor343 T g) g).trans (Equiv.swap (anchor343 T p) p)
  refine ⟨e,fun h => (swap344 T p _).trans (swap344 T g h),?_,?_⟩
  · have h₁ : g ≠ anchor343 T p := fun h => hd ((label343 T p).symm.trans (congrArg T.label h.symm))
    have h₂ : g ≠ p := fun h => hd (congrArg T.label h.symm)
    simp only [e,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · have h₁ : anchor343 T p ≠ anchor343 T g := by
      intro h
      apply hd
      rw [← label343 T p,h,label343]
    have h₂ : anchor343 T p ≠ g := fun h => hd ((label343 T p).symm.trans (congrArg T.label h))
    simp only [e,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h₁ h₂,Equiv.swap_apply_left]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.swap344
#print axioms Erdos366.Skeleton.Neutral.double344
