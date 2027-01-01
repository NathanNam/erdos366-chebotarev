import CD76Quote
namespace Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {κ β : Type} [Finite κ] {F : κ → α → Type} [∀ l i, Finite (F l i)]
    [∀ l i, Ring (F l i)] {t : Tree β Unit}
    {w : ∀ i, Q i → Fibre F i} {z : β → ∀ i, P i → Fibre F i}

omit [∀ l i, Finite (F l i)] [∀ l i, Ring (F l i)] in
theorem tuple_typed (ty : ∀ l, Δ.Typed J (coord l w)) :
    Δ.Typed J w := by
  have e : ∀ᶠ i in u, ∀ l, (Δ.A i).Typed J (coord l w i) :=
    eventually_all.mpr ty
  exact e.mono fun _ a _ _ h => funext fun l => a l h

omit [∀ l i, Finite (F l i)] [∀ l i, Ring (F l i)] in
theorem tuple_stocks (hz : ∀ l, Stocks Γ (leavesAt l z) t) : Stocks Γ z t := by
  induction t with
  | leaf B n =>
    exact ⟨tuple_typed (w := z n) (fun l => (hz l).1),
      (Ctx.at_pi (X := F)).mpr (fun l => (hz l).2)⟩
  | node _ _ _ _ il ir => exact ⟨il (fun l => (hz l).1),ir (fun l => (hz l).2)⟩

/-- The individual tests are allowed to use the whole product. Even
when the separate evaluations use different auxiliary variables,
they must take place in a common extension for the joint quote. -/
theorem product_price {d : α → ℝ} {e : Asymptotic u}
    (hd : Tendsto d (u : Filter α) atTop) (ht : Ordered I t)
    (stock : ∀ a, Stocks Γ (leavesAt a z) t)
    (ch : Chain Γ Δ j e) (ty : ∀ a, Δ.Typed (rootSector t) (coord a w))
    (good : ∀ a, Matches Δ I (times (F a)) (pull (leavesAt a z) j) t h (coord a w))
    (q : Schedule T P (Fibre F) (rootSector t) h) :
    ∃ r, (∀ r', Separate Γ I z t q r' ↔ r' = r) ∧ |joint q Δ j w - r| ≤ e := by
  have hz := tuple_stocks stock
  obtain ⟨r,pr,uniq⟩ := projection_price hd ht hz (times (Fibre F)) q
  refine ⟨r,fun r' => ?_,compare_chain pr ch (tuple_typed ty) ?_⟩
  · rw [separate_iff hd ht hz]
    exact ⟨uniq r',fun e => e.symm ▸ pr⟩
  intro D _ _ Ξ l ex y s
  apply (World.at_pi (X := F)).mpr
  exact fun a => good a ex _ (Erdos366.Projection.coordinates ht s a)

end
end Erdos366.MixedGate
