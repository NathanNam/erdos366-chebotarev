import AS76Supply
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationTransport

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

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {d : α → ℝ}

/-- The entry at each index is a literal summand in the context. -/
def HasBody (Γ : Ctx T P) (j : ∀ i, P i → X) (b : ∀ i, Body (T.lab i) X) :=
  ∀ᶠ i in u, ∃ c, Γ.b i = (b i).comap (j i) + c

def AtZero (Γ : Ctx T P) (j : ∀ i, P i → X) :=
  Γ.At (X := fun _ => X) 0 j

variable {b c : ∀ i, Body (T.lab i) X}

omit [Fintype X] [Nonempty X] in
theorem split_body (h : HasBody Γ f (fun i => b i + c i)) :
    HasBody Γ f b ∧ HasBody Γ f c := by
  constructor
  · filter_upwards [h] with i hi
    obtain ⟨e,he⟩ := hi
    exact ⟨(c i).comap (f i)+e,by rw [he,Body.comap_add,add_assoc]⟩
  · filter_upwards [h] with i hi
    obtain ⟨e,he⟩ := hi
    exact ⟨(b i).comap (f i)+e,by rw [he,Body.comap_add,add_comm ((b i).comap _),add_assoc]⟩

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
theorem move_body (j : Y → X) {l : ∀ i, P i → Y}
    (h : HasBody Γ l (fun i => (b i).comap j)) :
    HasBody Γ (fun i => j ∘ l i) b := by
  filter_upwards [h] with i hi
  obtain ⟨e,he⟩ := hi
  exact ⟨e,by rw [he,Body.comap_comap]⟩

omit [Nonempty X] [Fintype Y] [Nonempty Y] in
theorem take_tap (a : Plane) (g : X → Y)
    (h : HasBody Γ f (fun i => tap (T.lab i) a g)) :
    Γ.At (X := fun _ => Y) (fun _ => a) (fun i => g ∘ f i) := by
  apply Internal.Ctx.at_body
  filter_upwards [h] with i hi
  obtain ⟨e,he⟩ := hi
  rw [he,Body.comap_tap,add_right_comm,tap_add_self]

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
theorem zero_pair {j : ∀ i, P i → X × Y}
    (h : AtZero Γ (fun i => Prod.fst ∘ j i)) (k : AtZero Γ (fun i => Prod.snd ∘ j i)) :
    AtZero Γ j := by
  unfold AtZero at *
  exact h.pair k

end
end Erdos366.BaseChange
