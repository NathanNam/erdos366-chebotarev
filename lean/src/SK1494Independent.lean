import CY11History
import SK141Joint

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


open Erdos366.PacketCosts
variable {β K J X Y : Type} [Fintype β] {tag : β → Sector} {A : Env X} {B : Env Y}

def alongLeaf1494 (w : Erdos366.TwoCuts.Leaves E G tag A) {j : Y → X} (hj : B.Local A j) :
    Erdos366.TwoCuts.Leaves E G tag B where
  M := w.M
  L := w.L
  fin := w.fin
  ne := w.ne
  a := w.a
  hm := w.hm
  ha := w.ha
  hl := w.hl
  f := w.f ∘ j
  loc := w.loc.comp hj

variable (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
  (es : J → Erdos366.TwoCuts.Leaves E G tag B)

def dsum1494 : K ⊕ J → Erdos366.TwoCuts.Leaves E G tag (A.prod B) :=
  Sum.elim (fun k => alongLeaf1494 (ds k) (Env.local_fst (A:=A) (B:=B)))
    (fun j => alongLeaf1494 (es j) (Env.local_snd (A:=A) (B:=B)))

omit [IsGalois ℚ E] in
theorem independent1494 (hd : Independent ds) (he : Independent es) :
    Independent (dsum1494 ds es) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u v h
    refine Prod.ext (hd.1.1 ?_) (he.1.1 ?_)
    · exact funext fun k => congrFun h (.inl k)
    · exact funext fun j => congrFun h (.inr j)
  · intro z
    obtain ⟨x,hx⟩ := hd.1.2 (fun k => z (.inl k))
    obtain ⟨y,hy⟩ := he.1.2 (fun j => z (.inr j))
    refine ⟨(x,y),?_⟩
    funext i
    cases i with
    | inl k => exact congrFun hx k
    | inr j => exact congrFun hy j
  · intro I u v h
    exact ⟨hd.2 I u.1 v.1 (fun k => h (.inl k)),he.2 I u.2 v.2 (fun j => h (.inr j))⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.alongLeaf1494
#print axioms Erdos366.Skeleton.Neutral.dsum1494
#print axioms Erdos366.Skeleton.Neutral.independent1494
