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


open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.RemovalGate Erdos366.DigitPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

theorem extraRight1494 {X Y Z U W : Type}
    {A : Env X} {B : Env Y} {C : Env Z} {H : Env U} {M : Env W}
    {f : Y → X} {k : U → Z × X} {r : W → Y} {v : W → U}
    (loc : H.Local (C.prod A) k)
    (sq : FibreSquare B H M f (Prod.snd ∘ k) r v) :
    FibreSquare (C.prod B) H M (Prod.map id f) k
      (fun w => ((k (v w)).1,r w)) v := by
  refine ⟨?_,?_,?_⟩
  · funext w
    exact Prod.ext rfl (congrFun sq.commute w)
  · rintro ⟨z,y⟩ t h
    obtain ⟨w,⟨e,g⟩,un⟩ := sq.fill y t (congrArg Prod.snd h)
    refine ⟨w,⟨Prod.ext ?_ e,g⟩,?_⟩
    · exact (congrArg (fun x => (k x).1) g).trans (congrArg Prod.fst h.symm)
    · exact fun a p => un a ⟨congrArg Prod.snd p.1,p.2⟩
  · intro J a b
    rw [sq.rel]
    exact ⟨fun p => ⟨⟨(loc p.2).1,p.1⟩,p.2⟩,fun p => ⟨p.1.2,p.2⟩⟩

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D R : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {F : Ctx T D} {H : Ctx T R}

theorem replayRight1494 {j : ∀ i, Q i → P i} {a : Asymptotic u}
    (p : Replay Γ Δ j a) (F : Ctx T D) :
    Replay (F.prod Γ) (F.prod Δ) (fun i => Prod.map id (j i)) a := by
  obtain ⟨e,c,hc,go⟩ := p
  have hb : ∀ᶠ i in u, (F.prod Δ).b i =
      ((F.prod Γ).b i).comap (Prod.map id (j i)) + (c i).comap Prod.snd := by
    filter_upwards [hc] with i eq
    rw [Ctx.prod_b,Ctx.prod_b,eq,Body.comap_add,Body.comap_add,Body.comap_comap,
      Body.comap_comap,Body.comap_comap,add_assoc]
    rfl
  refine ⟨⟨?_,hb.mono fun i h => ⟨_,h⟩⟩,fun i => (c i).comap Prod.snd,hb,?_⟩
  · filter_upwards [e.local'] with i h
    exact fun _ _ _ s => ⟨s.1,h s.2⟩
  intro V fv nv Ξ k l
  obtain ⟨W,fw,nw,Ω,r,v,q,sq⟩ := go Ξ _ ((F.prod_ext_right Γ).trans l)
  refine ⟨W,fw,nw,Ω,fun i w => ((k i (v i w)).1,r i w),v,q,?_⟩
  filter_upwards [l.local',sq] with i loc s
  refine ⟨extraRight1494 loc s.1,?_⟩
  rw [Body.comap_comap]
  exact s.2

theorem replayProd1494 {j : ∀ i, Q i → P i} {k : ∀ i, R i → D i} {a b : Asymptotic u}
    (x : Replay Γ Δ j a) (y : Replay F H k b) :
    Replay (Γ.prod F) (Δ.prod H) (fun i => Prod.map (j i) (k i)) (a+b) :=
  replay_more (independent_replay x F) (replayRight1494 y Δ)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extraRight1494
#print axioms Erdos366.Skeleton.Neutral.replayRight1494
#print axioms Erdos366.Skeleton.Neutral.replayProd1494
