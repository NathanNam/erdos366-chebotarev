import AT76Congr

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

variable {X Y ι β δ α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y} {p : Path A B}
    {I : Sector} {H S s h : ℝ} {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι}
    {v : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P : α → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx T P} {f : ∀ i, P i → X}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {m : δ → ∀ i, G i →+ G i →+ G i} {φ : ∀ i, Vec ι →+ G i}

variable {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {Ξ : Ctx T D}
    {l : ∀ i, D i → (k i).V}

theorem see_after (a : Layout I S H F r x t p v) (b : Same p f Γ k I S H F r x t v)
    (c : Launched Γ k (fun _ => s) f x t Δ) (g : AtZero Γ f) (e : Δ.Ext Ξ l) :
    (canonical Ξ).Sees (p.read T s) (sample Ξ (fun i => (k i).top ∘ l i)) := by
  have upper : Δ.Local (fun _ => B) (fun i => (k i).top) := by
    unfold Ctx.Local
    rw [c.1]
    exact b.mono fun i hi => hi.1.upper
  have w : HasBody Ξ (fun i => (k i).top ∘ l i)
      (fun i => p.body (0 : Body (T.lab i) X) s) := by
    filter_upwards [b,e.more] with i hi he
    obtain ⟨d,hd⟩ := he
    rw [hd,congrFun c.2 i,fixed_body hi.1,Body.comap_add,Body.comap_comap,add_assoc]
    exact ⟨_,rfl⟩
  have z := (visible a Ξ _ s (fun _ => 0) (upper.ext e) w).2
  unfold AtZero at g
  apply And.right
  apply z
  apply (g.ext ((extends_ctx b c).trans e)).congr
  filter_upwards [b] with i hi
  funext u
  exact (congrFun hi.1.over (l i u)).symm

def inputs (φ : ∀ i, Vec ι →+ G i) (x : β → X → Vec ι) (f : ∀ i, P i → X) :=
  fun n i z => φ i (x n (f i z))

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] [∀ i, Finite (G i)] in
theorem supplied_inputs (hx : Inputs A x a₀ t) (hf : Γ.Local (fun _ => A) f)
    (hz : Supplied Γ f x t) (φ : ∀ i, Vec ι →+ G i) : Stocks Γ (inputs φ x f) t := by
  induction t with
  | leaf B n =>
    have h : Γ.At (X := fun _ => Vec ι) 0 (fun i a => x n (f i a)) := hz
    exact ⟨hf.mono fun i hi _ _ e => congrArg (φ i) (hx.1 (hi e)), h.map (fun i => φ i)⟩
  | node _ _ _ _ il ir => exact ⟨il hx.1 hz.1,ir hx.2 hz.2⟩

end
end Erdos366.TapPrice
