import CK11Square
namespace Erdos366.RemovalGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {X Y U V Z W : Type} [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] {A : Env X} {B : Env Y}
    {C : Env U} {D : Env V} {E : Env Z} {F : Env W}
    {p : Path A B} {q : Path C D} {r : Path E F}
    {f : U → X} {m : Z → U} {g : V → Y} {h : W → Y}

/-- Two copies of one fixed finite design over nested contexts. -/
theorem link_copies (a : Square p q f g) (b : Square p r (f ∘ m) h)
    (e : E.Local C m) :
    ∃ l : W → V, FibreSquare D E F q.back m l r.back ∧ g ∘ l = h := by
  have pick (w : W) : ∃ v, q.back v = m (r.back w) ∧ g v = h w :=
    (a.glue (m (r.back w)) (h w) (congrFun b.over w)).exists
  choose l hl using pick
  refine ⟨l,⟨funext fun w => (hl w).1,?_,?_⟩,funext fun w => (hl w).2⟩
  · intro v z hz
    obtain ⟨w,⟨w₁,w₂⟩,hw⟩ :=
      b.glue z (g v) ((congrFun a.over v).trans (congrArg f hz))
    have hv : l w = v := by
      apply (a.glue (m z) (g v) ((congrFun a.over v).trans (congrArg f hz))).unique
      · exact ⟨(hl w).1.trans (congrArg m w₁),(hl w).2.trans w₂⟩
      · exact ⟨hz,rfl⟩
    exact ⟨w,⟨hv,w₁⟩,fun w' eq => hw _ ⟨eq.2,(hl w').2.symm.trans (congrArg g eq.1)⟩⟩
  · intro J w w'
    constructor
    · intro eq
      have lower := r.local_map eq
      refine ⟨a.reflect ?_ ?_,lower⟩
      · rw [(hl w).1,(hl w').1]
        exact e lower
      · rw [(hl w).2,(hl w').2]
        exact b.upper eq
    · rintro ⟨x,y⟩
      apply b.reflect y
      rw [← (hl w).2,← (hl w').2]
      exact a.upper x

variable {β δ ι : Type} {L : PriceModel} [Fintype X] [Fintype U] [Fintype Z]

/-- All the zero taps in the launch rule move with the given assignment. -/
theorem floor_move (L : PriceModel) (f : U → X) (x : β → X → Vec ι) (t : Tree β δ) :
    floors L (replace f x) t = (floors L x t).comap f := by
  induction t with
  | leaf => rw [floors,floors,Body.comap_tap]; rfl
  | node _ _ _ _ il ir => rw [floors,floors,Body.comap_add,il,ir]

theorem launch_body (a : Square p q f g) (x : β → X → Vec ι) (t : Tree β δ)
    (c : Body L U) (s : ℝ) :
    q.body (c + floors L (replace f x) t) s =
      c.comap q.back + (p.body (floors L x t) s).comap g := by
  rw [floor_move,add_comm,a.bodies,add_comm]

omit [Fintype U] in
/-- The comparison of additional bodies survives pullback without using
a difference of bodies, including the zero taps of repeated leaves. -/
theorem replay_site (a : Square p q f g) (b : Square p r (f ∘ m) h)
    (e : E.Local C m) (x : β → X → Vec ι) (t : Tree β δ) (c : Body L Z) (s : ℝ) :
    ∃ l : W → V, FibreSquare D E F q.back m l r.back ∧
      r.body (c + floors L (replace (f ∘ m) x) t) s =
        c.comap r.back + ((p.body (floors L x t) s).comap g).comap l := by
  obtain ⟨l,sq,top⟩ := link_copies a b e
  exact ⟨l,sq,by rw [launch_body b,Body.comap_comap,top]⟩
end
end Erdos366.RemovalGate
