import AS76Design
import AS76Pair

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

def replace (σ : U → X) (x : β → X → Vec ι) := fun n => x n ∘ σ

omit [Fintype X] [Nonempty X] [Fintype U] [Nonempty U] [Fintype ι] [DecidableEq ι] in
theorem replace_inputs (f : D.Local A σ) (hx : Inputs A x a₀ t) :
    Inputs D (replace σ x) a₀ t := by
  induction t with
  | leaf => exact ⟨hx.1.comp f,hx.2.1,fun u => hx.2.2 (σ u)⟩
  | node _ _ _ _ l k => exact ⟨l hx.1,k hx.2⟩

omit [Fintype X] [Nonempty X] [Fintype U] [Nonempty U] [Fintype ι] [DecidableEq ι] in
theorem replace_through (f : Square p p' σ τ) (x : β → X → Vec ι) :
    replace τ (throughPath p x) = throughPath p' (replace σ x) := by
  funext n z
  exact congrArg (x n) (congrFun f.over z)

omit [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι] in
theorem replace_raw (f : Square q q' τ ρ) (M : Law ι) (v : Y → Vec ι) (w : Z → Vec ι) :
    raw q M v w ∘ ρ = raw q' M (v ∘ τ) (w ∘ ρ) := by
  funext z
  exact congrArg (fun y => M (v y) (w (ρ z))) (congrFun f.over z)

/-- Transport an already chosen implementation. At each stage the second
factor is rebuilt over the pullback of the first, keeping the plans literally. -/
theorem transport (h : Layout I S H F r x t p v) (f : D.Local A σ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (E : Env V) (p' : Path D E)
      (τ : V → Y), Square p p' σ τ ∧ Layout I S H F r (replace σ x) t p' (v ∘ τ) := by
  induction h generalizing U with
  | leaf x J n =>
    exact ⟨U,_,_,D,stay D,σ,unit_square f,.leaf (replace σ x) J n⟩
  | @node X Y Z _ _ _ _ _ _ A B C x l k J m g a p q v w r t _ _ hg hv il ik =>
    obtain ⟨V,_,_,E,p',τ,hp,hl⟩ := il f
    obtain ⟨W,_,_,G,q',ρ,hq,hk⟩ := ik hp.upper
    rw [replace_through hp] at hk
    have e := replace_raw hq (F m) v w
    have c := pair_square hq.upper g J (raw q (F m) v w) H
    rw [e] at c
    refine ⟨Stage g W ι,_,_,env g G J ι,attachNode p' q' g J (F m) (v ∘ τ) (w ∘ ρ) H,
      extend ρ g ι,square_follow (square_follow hp hq) c,?_⟩
    have size : ∀ z, Bound a (raw q' (F m) (v ∘ τ) (w ∘ ρ) z) := by
      rw [← e]
      exact fun z => hv (ρ z)
    exact Layout.node hl hk hg size

end
end Erdos366.BaseChange
