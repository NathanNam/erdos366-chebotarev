import AU76Family
import AU76Separate


namespace Erdos366.Projection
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

variable {X Y ι β δ α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y} {p : Path A B}
    {I : Sector} {H S s h : ℝ} {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι}
    {v : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P : α → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx T P} {f : ∀ i, P i → X}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {m : δ → ∀ i, G i →+ G i →+ G i} {φ : ∀ i, Vec ι →+ G i}

/-- One choice of cuts before the background context, scale, quotients and readings.
The old price can use separate realizations of every coordinate term. -/
theorem projected_tree {R : Type} [Ring R] {t : Tree β Unit} {b : ℝ}
    (e : Vec ι ≃+ R) (hS : 1 ≤ S) (hb : 0 ≤ b)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) :
    let H := 3^depth t * (b/3)
    let F : Unit → Law ι := fun _ => Erdos366.QuotientTerm.coordinates e
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (p : Path A B)
      (v : Y → Vec ι) (r : Design),
      Layout I S H F r x t p v ∧ B.Typed (rootSector t) v ∧
      (∀ y, Bound (sizeCost S F a₀ t) (v y)) ∧
      ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
        [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx T P) (f : ∀ i, P i → X),
        Γ.Local (fun _ => A) f → Supplied Γ f x t →
        ∃ k : ∀ i, Copy (Γ.A i) Y, Same p f Γ k I S H F r x t v ∧
        ∀ s : ℝ, 0 ≤ s → ∃ Δ, Estimate p Γ k x t v (fun _ => s) H S f Δ ∧
        ∀ {d : α → ℝ}, Tendsto d (u : Filter α) atTop → (AtZero Γ f ∨ Determines x t) →
        ∀ {κ : Type} [Finite κ] {D : κ → α → Type} [∀ l i, Finite (D l i)]
          [∀ l i, Ring (D l i)] (π : ∀ l i, R →+* D l i)
          (q : Schedule T P (Fibre D) (rootSector t) (s*b)),
          ∃ w : Asymptotic u,
            (∀ w', Separate Γ I (inputs (reduced e (productHom π)) x f) t q w' ↔ w' = w) ∧
            |joint q Δ (fun i => (k i).run.back) (output (reduced e (productHom π)) v k) - w| ≤
              error u ι t (fun _ => s) H S := by
  intro H F
  obtain ⟨Y,_,_,B,p,v,r,a,ty,bnd,all⟩ := projected_family e hS hb ht hx
  refine ⟨Y,_,_,B,p,v,r,a,ty,bnd,?_⟩
  intro α u T P _ _ Γ f hf g
  obtain ⟨k,hk,launch⟩ := all Γ f hf g
  refine ⟨k,hk,?_⟩
  intro s hs
  obtain ⟨Δ,current,prices⟩ := launch s hs
  refine ⟨Δ,current,?_⟩
  intro d hd z κ _ D _ _ π q
  obtain ⟨w,hw,bound⟩ := prices hd z (productHom π) q
  exact ⟨w,fun w' => (separate_iff hd ht (supplied_inputs hx hf g
    (reduced e (productHom π)))).trans (hw w'),bound⟩

end
end Erdos366.Projection
