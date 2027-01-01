import AY78Aligned


namespace Erdos366.SharedEval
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {κ : Type} {F : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]

def asks (T : Series u) (x : ∀ j i, Q i → F j i) (q : List κ)
    (a : κ → ℝ) : List (Request T Q) :=
  q.map fun j => ticket T (G := F j) (x j) (a j)

omit [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] in
theorem sum_step (x : ∀ j i, Q i → F j i) (k : κ) (q : List κ) (a : κ → ℝ)
    (Γ : Ctx T P) (l : ∀ i, P i → Q i) :
    Γ.price + sequential (asks T x (k::q) a) Γ l =
      let B := Γ.att (X := F k) (Raw.tap (fun _ => up (a k))) (fun i => x k i ∘ l i)
      B.price + sequential (asks T x q a) B (fun i => l i ∘ Prod.fst) := by
  simp only [asks,List.map_cons,ticket,sequential,Ctx.inc,Raw.tap,Raw.seed_price_ofBody]
  abel

omit [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] in
theorem total_bound (ht : t ∈ Set.Icc (0:ℝ) 1) (x : ∀ j i, Q i → F j i) (q : List κ)
    {a b c : κ → ℝ} (hc : ∀ k ∈ q, c k = (1-t)*a k + t*b k)
    (w : Aligned t Γ Δ Ξ) (l : ∀ i, P i → Q i) :
    Ξ.price + sequential (asks T x q c) Ξ l ≤
      (1-t) • (Γ.price + sequential (asks T x q a) Γ l) +
      t • (Δ.price + sequential (asks T x q b) Δ l) := by
  induction q generalizing P with
  | nil => simpa only [asks,List.map_nil,sequential,add_zero] using w.price ht
  | cons k q ih =>
    rw [sum_step,sum_step,sum_step]
    exact ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))
      (w.taps (l := a k) (r := b k) (m := c k) (G := F k) (fun i => x k i ∘ l i) (hc k (by simp))) (fun i => l i ∘ Prod.fst)

end
end Erdos366.SharedEval
