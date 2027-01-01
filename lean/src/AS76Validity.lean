import AS76Design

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

/-- Pricing and observation for any recorded plan, with no new choice of cuts.
The size estimate of a particular implementation transports pointwise. -/
theorem valid (h : Layout I S H F r x t p v) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) :
    B.Typed (rootSector t) v ∧ Priced S H x t p v ∧ Observed I H F x t p v := by
  induction h with
  | leaf =>
    refine ⟨hx.1,?_,?_⟩
    · intro L b hb hu s _
      rw [nodes,Nat.cast_zero,zero_mul]
      exact ⟨base_regular hb,hu⟩
    · intro α u T W s hs z hz G _ _ φ f hf
      rfl
  | @node X Y Z _ _ _ _ _ _ A B C x l k J m g a p q v w r t _ _ hg hv il ik =>
    obtain ⟨tv,pl,ol⟩ := il ht.2.2.1 hx.1
    obtain ⟨tw,pk,ok⟩ := ik ht.2.2.2 (inputs_pull p hx.2)
    have ty := product_typed (F m) (inside ht.2.2.1) (inside ht.2.2.2)
      (tv.comp q.local_map) tw
    exact ⟨output_type C g.mid g.drop₁ J g.drop₂ ι g.r g.q,
      price_node hg hH hS ht tv tw hv pl pk,observe_node hg hH ty ol ok⟩

end
end Erdos366.BaseChange
