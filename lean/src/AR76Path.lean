import AR76Depth

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X Y Z ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {I J : Sector} {H S s a : ℝ}

/-- A finite enlargement, with its body operation, total seeds, and readings.
The space, projection and environment are independent of scale and quotient. -/
structure Path (A : Env X) (B : Env Y) where
  back : Y → X
  local_map : B.Local A back
  body : ∀ {L : PriceModel}, Body L X → ℝ → Body L Y
  seeds : PriceModel → ℝ → ℝ
  read : ∀ {α : Type} {u : Ultrafilter α} (T : Series u), ℝ → Read T (fun _ : α => B)

def stay (A : Env X) : Path A A where
  back := id
  local_map := fun _ _ _ h => h
  body := fun b _ => b
  seeds := fun _ _ => 0
  read := fun _ _ => ⊥

def follow (p : Path A B) (q : Path B C) : Path A C where
  back := p.back ∘ q.back
  local_map := p.local_map.comp q.local_map
  body := fun b s => q.body (p.body b s) s
  seeds := fun L s => p.seeds L s + q.seeds L s
  read := fun T s => (p.read T s).comap (fun _ => q.back) ⊔ q.read T s

def cutPath (p : Plan) (A : Env X) (J : Sector) (v : X → Vec ι) (H : ℝ) :
    Path A (env p A J ι) where
  back := previous p X ι
  local_map := project p A J ι
  body := fun b => attachPair p b v H
  seeds := fun L => fee p L J ι
  read := fun T => stageRead T p A J v H

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

def backVal (W : World T) (p : Path A B) (w : W.Val (fun _ => Y)) :
    W.Val (fun _ => X) := fun i t => p.back (w i t)

omit [Fintype X] [Nonempty X] in
theorem sees_both {p : Path A B} {q : Path B C} {w : W.Val (fun _ => Z)}
    (hw : W.Sees ((follow p q).read T s) w) :
    W.Sees (p.read T s) (backVal W q w) ∧ W.Sees (q.read T s) w := by
  obtain ⟨u,v⟩ := World.sees_sup.mp hw
  exact ⟨((World.sees_comap (.of_forall fun _ => q.local_map)).mp u).2,v⟩

end
end Erdos366.QuotientTerm
