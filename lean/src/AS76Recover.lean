import AS76SupplyTap

namespace Erdos366.BaseChange
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm
open scoped Classical
open Filter

variable {X Y Z U V W ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {D : Env U} {E : Env V} {G : Env W}
    {I J : Sector} {H S s a : ℝ} {p : Path A B} {p' : Path D E} {q : Path B C} {q' : Path E G}
    {σ : U → X} {τ : V → Y} {ρ : W → Z}

variable {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {a₀ : β → ℝ}

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {d : α → ℝ}

def Determines (x : β → X → Vec ι) (t : Tree β δ) :=
  ∀ a b, Leaves (fun _ n => x n a = x n b) t → a = b

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem tuple_tap (h0 : Supplied Γ f x t) :
    ∃ (Z : Type) (z : X → Z), AtZero Γ (fun i => z ∘ f i) ∧
      ∀ a b, z a = z b → Leaves (fun _ n => x n a = x n b) t := by
  induction t with
  | leaf _ n => exact ⟨_,x n,h0,fun _ _ h => h⟩
  | node _ _ _ _ il ik =>
    obtain ⟨V,v,hv,iv⟩ := il h0.1
    obtain ⟨W,w,hw,iw⟩ := ik h0.2
    unfold AtZero at hv hw
    refine ⟨V × W,fun a => (v a,w a),hv.pair hw,?_⟩
    intro a b e
    exact ⟨iv a b (Prod.mk.inj e).1,iw a b (Prod.mk.inj e).2⟩

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem recover (h0 : Supplied Γ f x t) (e : Determines x t) : AtZero Γ f := by
  obtain ⟨Z,z,hz,eq⟩ := tuple_tap h0
  unfold AtZero at hz ⊢
  apply hz.of_factors
  exact .of_forall fun i a b h => e _ _ (eq _ _ h)

end
end Erdos366.BaseChange
