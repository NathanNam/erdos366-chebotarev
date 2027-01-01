import CD76Final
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
variable {X Y Z W V U : Type}
  {B : Env Y} {C : Env Z} {D : Env W} {F : Env V} {H : Env U}
  {f : Y → X} {g : Z → X} {p : W → Y} {q : W → Z}

/-- A common assignment is precisely a pair with the same old coordinates.
The sector relation is the one induced by both projections. -/
structure FibreSquare (B : Env Y) (C : Env Z) (D : Env W)
    (f : Y → X) (g : Z → X) (p : W → Y) (q : W → Z) : Prop where
  commute : f ∘ p = g ∘ q
  fill : ∀ y z, f y = g z → ∃! w, p w = y ∧ q w = z
  rel : ∀ J w v, D.rel J w v ↔ B.rel J (p w) (p v) ∧ C.rel J (q w) (q v)

theorem mirror (a : FibreSquare B C D f g p q) :
    FibreSquare C B D g f q p := by
  refine ⟨a.commute.symm,?_,fun J w v => (a.rel J w v).trans and_comm⟩
  intro z y eq
  obtain ⟨w,e,u⟩ := a.fill y z eq.symm
  exact ⟨w,e.symm,fun v s => u v s.symm⟩

theorem paste {h : V → Y} {r : U → V} {l : U → W}
    (a : FibreSquare B C D f g p q) (b : FibreSquare F D H h p r l)
    (loc : F.Local B h) : FibreSquare F C H (f ∘ h) g r (q ∘ l) := by
  refine ⟨?_,?_,?_⟩
  · funext w
    exact (congrArg f (congrFun b.commute w)).trans (congrFun a.commute (l w))
  · intro v z eq
    obtain ⟨w,⟨hy,hz⟩,hw⟩ := a.fill (h v) z eq
    obtain ⟨u,⟨hv,hl⟩,hu⟩ := b.fill v w hy.symm
    refine ⟨u,⟨hv,(congrArg q hl).trans hz⟩,?_⟩
    rintro u' ⟨u₁,u₂⟩
    exact hu u' ⟨u₁,hw _ ⟨(congrFun b.commute u').symm.trans (congrArg h u₁),u₂⟩⟩
  · intro J u v
    rw [b.rel,a.rel]
    refine ⟨fun h => ⟨h.1,h.2.2⟩,fun e => ⟨e.1,?_,e.2⟩⟩
    rw [← show h (r u) = p (l u) from congrFun b.commute u,
        ← show h (r v) = p (l v) from congrFun b.commute v]
    exact loc e.1

/-- The two orders of constructing the fibre product preserve both maps. -/
theorem compare_square {r : V → Y} {l : V → Z}
    (a : FibreSquare B C D f g p q) (b : FibreSquare B C F f g r l) :
    ∃ e : W ≃ V, D.IsIso F e ∧ r ∘ e = p ∧ l ∘ e = q := by
  choose j hj uj using fun w => (b.fill (p w) (q w) (congrFun a.commute w) : ∃ v, (r v = p w ∧ l v = q w) ∧ ∀ v', r v' = p w ∧ l v' = q w → v' = v)
  have bij : Function.Bijective j := by
    constructor
    · intro v w he
      apply (a.fill (p w) (q w) (congrFun a.commute w)).unique _ (by exact ⟨rfl,rfl⟩)
      exact ⟨(hj v).1.symm.trans ((congrArg r he).trans (hj w).1),
        (hj v).2.symm.trans ((congrArg l he).trans (hj w).2)⟩
    · intro v
      obtain ⟨w,⟨w₁,w₂⟩,_⟩ := a.fill (r v) (l v) (congrFun b.commute v)
      exact ⟨w,(uj w v ⟨w₁.symm,w₂.symm⟩).symm⟩
  refine ⟨Equiv.ofBijective j bij,?_,funext fun w => (hj w).1,funext fun w => (hj w).2⟩
  intro J v w
  change D.rel J v w ↔ F.rel J (j v) (j w)
  rw [a.rel,b.rel,(hj v).1,(hj v).2,(hj w).1,(hj w).2]
end
end Erdos366.RemovalGate
