import CQ11Base
namespace Erdos366.BillIdentity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T Q} {j : ∀ i, Q i → P i} {A : ∀ i, Env (P i)}
variable {Λ X : Type} [AddCommGroup X] {V : Λ → α → Type} [∀ w i, AddCommGroup (V w i)]

/-- Terminal joint price in the internal context. The recursion attaches
all fresh seeds and adds all output taps. It never takes a difference. -/
def terminal (T : Series u) (g : ∀ w i, X →+ V w i) (a : Λ → ℝ) :
    List (Request T P ⊕ Λ) →
    ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)],
      Ctx T Q → (∀ i, Q i → P i) → (∀ i, Q i → X) → Asymptotic u
  | [], _, _, _, Θ, _, _ => Θ.price
  | .inl b :: q, _, _, _, Θ, j, x =>
    terminal T g a q (Θ.att b.probe (fun i => b.port i ∘ j i))
      (fun i => j i ∘ Prod.fst) (fun i => x i ∘ Prod.fst)
  | .inr w :: q, _, _, _, Θ, j, x =>
    terminal T g a q (plusTap Θ (a w) (U := V w) (fun i => g w i ∘ x i)) j x

def deduction (q : Request T P ⊕ Λ) : Asymptotic u :=
  Sum.elim (fun b => b.probe.seed.price) (fun _ => 0) q

/-- Includes literal taps, even with infinite targets. The evaluation
is relative to the given background, which can be quite arbitrary. -/
theorem bill_identity (g : ∀ w i, X →+ V w i) (a : Λ → ℝ)
    (l : List (Request T P ⊕ Λ)) (Γ : Ctx T Q) (j : ∀ i, Q i → P i)
    (x : ∀ i, Q i → X) :
    billOf T g a l Γ j x =
      terminal T g a l Γ j x - Γ.price - (l.map deduction).sum := by
  induction l generalizing Q with
  | nil => simp [billOf, terminal]
  | cons b l ih =>
    cases b with
    | inl b =>
      rw [billOf, terminal, ih, List.map_cons, List.sum_cons]
      unfold Ctx.inc
      change _ = _ - _ - (b.probe.seed.price + _)
      abel
    | inr w =>
      rw [billOf, terminal, List.map_cons, List.sum_cons]
      dsimp only [deduction, Sum.elim]
      rw [ih]
      abel

variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
open Erdos366.DigitPrice Erdos366.BatchGate Erdos366.BillGate
variable {β K : Type} [Fintype β] {G : ℕ}

theorem schedule_deductions (Z : ScaledModel v κ) {P : Z.ι → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx Z.series P}
    {tag : β → Sector} (new : K → LeafData E G tag Γ)
    (c : β → ℝ) (ε : ℝ) (R₀ : K → List (Entry β E)) (R : List (Entry β E))
    (order : List K) {Q : Z.ι → Type} (j : ∀ i, Q i → P i) (l : List Λ) :
    (((l.map Sum.inr : List (Request Z.series Q ⊕ Λ)) ++
      ((schedule Z new c ε R₀ R order).map (along j)).map (Sum.inl (β := Λ))).map
        deduction).sum =
      (order.map fun a => deductions Z (batch G) tag c ε (R₀ a ++ R)).sum := by
  rw [List.map_append,List.sum_append]
  have ht : ((l.map (Sum.inr (α := Request Z.series Q))).map deduction).sum = 0 := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih,add_zero]
      rfl
  rw [ht,zero_add]
  induction order with
  | nil => rfl
  | cons a order ih =>
    unfold schedule at *
    rw [List.flatMap_cons,List.map_append,List.map_append,List.map_append,
      List.sum_append,ih,List.map_cons,List.sum_cons]
    simp only [requests, deductions, seedsOf, List.map_map]
    rfl

end
end Erdos366.BillIdentity
