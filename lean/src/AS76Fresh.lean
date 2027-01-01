import AS76Floor
import AS76Product
import AS76Validity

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

def width (ι : Type) [Fintype ι] (t : Tree β δ) (s H S : ℝ) :=
  (nodes t : ℝ) * allowance (Fintype.card ι) s H S

/-- Arbitrary fresh factors, including readings depending on both the
old and fresh variables, with exactly the original allowance. -/
theorem fresh (h : Layout I S H F r x t p v) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) {L : PriceModel} {b : Body L X}
    (hb : b.Sep) (h0 : FloorLeaves b x t) (hs : 0 ≤ s)
    (C : Env Z) (c : Body L (X × Z)) (hc : (b.comap Prod.fst + c).Sep) :
    |(((p.body b s).comap Prod.fst + c.comap (along p Z)).cost (B.prod C) -
        (p.body b s).cost B) - ((b.comap Prod.fst + c).cost (A.prod C) - b.cost A)| ≤
          width ι t s H S := by
  have local' : (A.prod C).Local A Prod.fst := fun _ _ _ e => e.1
  obtain ⟨V,_,_,E,q,j,sq,hq⟩ := transport h local'
  have r₁ := ((valid h hS hH ht hx).2.1 hb h0 s hs).1
  have r₂ := ((valid hq hS hH ht (replace_inputs local' hx)).2.1
    hc (inherited h0 _ c) s hs).1
  rw [← product_price sq b c s r₂.1]
  obtain ⟨_,a₁,b₁,_⟩ := r₁
  obtain ⟨_,a₂,b₂,_⟩ := r₂
  rw [sq.fees] at a₂ b₂
  unfold width
  exact abs_le.mpr ⟨by linarith only [a₂,b₁],by linarith only [a₁,b₂]⟩

omit [Fintype X] [Nonempty X] [Fintype U] [Nonempty U] in
theorem fixed_body (s : Square p p' σ τ) {L : PriceModel} (c : Body L U) (a : ℝ) :
    p'.body c a = (p.body (0 : Body L X) a).comap τ + c.comap p'.back := by
  simpa only [Body.comap_zero,zero_add] using s.bodies (0 : Body L X) c a

end
end Erdos366.BaseChange
