import AT76Path

namespace Erdos366.TapPrice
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {R : α → Type} [∀ i, Finite (R i)] [∀ i, Nonempty (R i)] {ε : Asymptotic u}

def amount (Γ : Ctx T P) (C : ∀ i, Env (R i)) (c : ∀ i, Body (T.lab i) (P i × R i)) :=
  Asymptotic.mk u fun i => ((Γ.b i).comap Prod.fst + c i).cost ((Γ.A i).prod (C i))

def moved (j : ∀ i, Q i → P i) (c : ∀ i, Body (T.lab i) (P i × R i)) :=
  fun i => (c i).comap (fun w : Q i × R i => (j i w.1,w.2))

def Sep (Γ : Ctx T P) (c : ∀ i, Body (T.lab i) (P i × R i)) :=
  ∀ᶠ i in u, ((Γ.b i).comap Prod.fst + c i).Sep

/-- A single common allowance for every comparison with extra variables. -/
def Margin (Γ : Ctx T P) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (ε : Asymptotic u) :=
  0 ≤ ε ∧ ∀ {R : α → Type} [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    (C : ∀ i, Env (R i)) (c : ∀ i, Body (T.lab i) (P i × R i)),
    Sep Γ c → Sep Δ (moved (T := T) j c) →
    |(amount Δ C (moved (T := T) j c) - Δ.price) - (amount Γ C c - Γ.price)| ≤ ε

def charge (S : Raw T G) (x : ∀ i, P i → G i) :=
  fun i => (S.b i).comap (fun z : P i × S.Y i => (x i z.1,z.2))

/-- Retain the attachment and a further body as a single block. -/
def block (S : Raw T G) (x : ∀ i, P i → G i)
    (c : ∀ i, Body (T.lab i) ((P i × S.Y i) × R i)) :=
  fun i => ((charge S x i).comap Prod.fst + c i).comap (Equiv.prodAssoc ..).symm

theorem flatten (S : Raw T G) (x : ∀ i, P i → G i) (C : ∀ i, Env (R i))
    (c : ∀ i, Body (T.lab i) ((P i × S.Y i) × R i)) (h : Sep (Γ.att S x) c) :
    Sep Γ (block S x c) ∧
      amount Γ (fun i => (S.B i).prod (C i)) (block S x c) = amount (Γ.att S x) C c := by
  have eq (i : α) : (Γ.b i).comap Prod.fst + block S x c i =
      (((Γ.att S x).b i).comap Prod.fst + c i).comap (Equiv.prodAssoc ..).symm := by
    simp only [block,charge,Ctx.att_b,Body.comap_add,Body.comap_comap,add_assoc]
    rfl
  constructor
  · filter_upwards [h] with i hi
    rw [eq]
    exact hi.comap (Equiv.prodAssoc ..).symm.injective
  · apply Asymptotic.mk_congr
    filter_upwards [h] with i hi
    rw [eq]
    exact Cone.costs.cost_iso (e := (Equiv.prodAssoc ..).symm)
      (fun _ _ _ => and_assoc.symm) hi

end
end Erdos366.TapPrice
