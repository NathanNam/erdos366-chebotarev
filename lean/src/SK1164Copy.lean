import SK1163End
import SK1092End
import OAI.NumberTheory.Beal.Cone.Entropy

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


open Finset Gauss Cone.Proof OAI.NumberTheory.ExtendedRiemannHypothesis
attribute [local instance] Cone.costs
set_option maxHeartbeats 3000000
set_option maxRecDepth 38000
variable {X : Type} [Finite X] [Nonempty X] (A : Env X) (V : View Plane X)

/-- A single threshold for *all* separating views with sites in F,
including varying finite alphabets. No price model or power leg chosen yet. -/
theorem commonLow1164 (I : Sector) (F : Finset Plane) :
    ∃ a : ℝ, ∀ t ≤ a, ∀ {Y : Type} [Finite Y] [Nonempty Y]
      (B : Env Y) (_ : B.Typed I id) (U : View Plane Y), U.Separates →
      (∀ s ∈ U.supp, s ∈ F) →
      ∀ (L : PriceModel) (d : Body L Y),
      (Body.view L U + d + Body.tap L (up t) id).cost B =
        (Body.view L U + d).cost B := by
  obtain ⟨m,hm⟩ := ProbeCalculus.Internal.exists_bound_temp I (F.image Neg.neg)
  refine ⟨-m,?_⟩
  intro t ht Y fy ny B hB U hu hf L d
  let := U.finite_supp.fintype
  let g (p : U.supp) (y : Y) := U.encode y p.val
  have hg (p : U.supp) : Holds (Body.view L U) (Body.taps L {p.val} (g p)) := by
    rw [Body.taps_singleton]
    apply Holds.mono holds_view
    apply Body.view_mono
    intro a x y k ha
    subst a
    exact (U.rel_layout_encode ..).mpr k
  have hs := (Body.sep_view (L:=L) hu).add_right d
  refine le_antisymm ?_ (Costs.cost_mono B hs (hs.add_right _) (Body.le_add ..))
  have e (x y : Y) : id x = id y ↔ ∀ p, g p x = g p y := by
    refine ⟨fun k p => congrArg (g p) k,fun k => hu (fun a => ?_)⟩
    by_cases ha : a ∈ U.supp
    · exact (U.rel_layout_encode ..).mp (k ⟨a,ha⟩)
    · exact U.rel_of_notMem ha _ _
  rw [← Body.taps_singleton,taps_split g e]
  refine price_free_sum (fun v => Body.cost v B) _ (fun p c => ?_)
  have hhold := ((hg p).right d).right c
  refine (Costs.cost_taps_eq (hs.add_right c) (hB.post (g p))
    (Finset.singleton_nonempty _) hhold {up t} ?_).le
  intro r hr x hx
  rw [mem_singleton] at hx
  subst x
  have h := hm r hr (-p.val) (mem_image.mpr ⟨p.val,hf _ p.property,rfl⟩)
  rw [temp_neg] at h
  rw [topTemp_singleton,temp_up]
  linarith only [h,ht]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.commonLow1164
