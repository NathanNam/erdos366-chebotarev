import AS76Context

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

open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)

variable {R : Type} [Ring R] {t : Tree β Unit} {x : β → X → Vec ι}
    {a₀ : β → ℝ} {b : ℝ}

/-- Fixed sites, charges and output across all admissible changes of
assignment space. The canonical comparison uses a constant scale and
an available old assignment, or recovery from the supplied leaves. -/
theorem fixed_cuts (e : Vec ι ≃+ R) (hS : 1 ≤ S) (hb : 0 ≤ b)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) :
    let H := 3^depth t * b
    let F : Unit → Law ι := fun _ => coordinates e
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (p : Path A B)
      (v : Y → Vec ι) (r : Design),
      Form I S H F x t p v ∧ Layout I S H F r x t p v ∧ B.Typed (rootSector t) v ∧
      (∀ y, Bound (sizeCost S F a₀ t) (v y)) ∧ Priced S H x t p v ∧
      ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
        [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
        (Γ : Ctx T P) (f : ∀ i, P i → X), Γ.Local (fun _ => A) f → Supplied Γ f x t →
        Over p I S H F r x t v Γ f ∧
        (∀ {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
          {j : ∀ i, Q i → P i}, Γ.Ext Ξ j → Over p I S H F r x t v Ξ (fun i => f i ∘ j i)) ∧
        ∀ {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
          {s : ℝ}, 0 ≤ s → Estimate p Γ k x t v (fun _ => s) H S f Δ →
          (AtZero Γ f ∨ Determines x t) →
        ∀ {G : α → Type} [∀ i, Finite (G i)] [∀ i, Ring (G i)] (π : ∀ i, R →+* G i),
          let W := canonical Δ
          let w := sample Δ (fun i => (k i).top)
          let m : Unit → ∀ i, G i →+ G i →+ G i := fun _ _ => AddMonoidHom.mul
          let y := fun n => image W (backVal W p w) (reduced e π) (x n)
          Covers W I m y (s*H) t (image W w (reduced e π) v) ∧
          ∀ z, Realizes W I m y t z → W.At (up (s*b)) (image W w (reduced e π) v - z) := by
  intro H F
  obtain ⟨Y,_,_,B,p,v,form,tv,sv,price,root⟩ := ring_shadows e hS hb ht hx
  obtain ⟨r,l⟩ := mark form
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨Y,_,_,B,p,v,r,erase l,l,tv,sv,price,?_⟩
  intro α u T P _ _ Γ f hf h0
  refine ⟨in_context l ht hx hS hH hf h0,?_,?_⟩
  · intro Q _ _ Ξ j hj
    exact in_extension l ht hx hS hH hf h0 hj
  · intro k Δ s hs hc z G _ _ π
    exact root (W := canonical Δ) hs (hc.2.2.2.2.2.2 s rfl z) π

end
end Erdos366.BaseChange
