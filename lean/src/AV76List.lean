import AV76Body


namespace Erdos366.Literal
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
    {ι : Type} {h a : ℝ} {r : ℕ}

/-- Interleaved price with literal, potentially infinite-target taps.
Only ordinary requests introduce extra variables. -/
def charge {U : Type} : Menu T P h →
    ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)],
      Ctx T Q → (∀ i, Q i → P i) → (∀ i, Q i → U) → Asymptotic u
  | [], _, _, _, _, _, _ => 0
  | .inl b :: q, _, _, _, Δ, j, x =>
    Δ.inc b.probe (fun i => b.port i ∘ j i) +
    charge q (Δ.att b.probe (fun i => b.port i ∘ j i)) (fun i => j i ∘ Prod.fst)
      (fun i => x i ∘ Prod.fst)
  | .inr a :: q, _, _, _, Δ, j, x =>
    (raise Δ a.val x).price - Δ.price + charge q (raise Δ a.val x) j x

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem finite_charge {U : Type} [Finite U] [AddCommGroup U]
    (q : Menu T P h) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (x : ∀ i, Q i → U) :
    charge q Δ j x = bill (G := fun _ => U) q Δ j x := by
  induction q generalizing Q with
  | nil => rfl
  | cons b q ih =>
    cases b with
    | inl b =>
      rw [charge,ih]
      unfold bill
      rw [List.map_cons,sequential]
      exact congrArg (_ + ·) (reindex (G := fun _ => U) q j x
        (Δ.att b.probe (fun i => b.port i ∘ j i)) (fun _ => Prod.fst)).symm
    | inr a =>
      rw [charge,ih]
      unfold bill
      rw [List.map_cons,sequential]
      apply congrArg₂ (· + ·)
      · exact (Ctx.inc_tap (X := fun _ => U) Δ (fun _ => up a.val) x).symm
      · exact (iso_list (q.map (bind (G := fun _ => U) T j x))
          (attach_equiv Δ a.val x) (fun _ => id)).symm

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem literal_eq {Y : Type} [Finite ι] {v : Y → Vec ι} (hv : Fits v r)
    (q : Menu T P h) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (z : ∀ i, Q i → Y) :
    charge q Δ j (fun i => v ∘ z i) =
      bill (G := fun _ => Digits ι r) q Δ j (fun i => encode ι r ∘ v ∘ z i) := by
  rw [← finite_charge]
  induction q generalizing Q with
  | nil => rfl
  | cons b q ih =>
    cases b with
    | inl b =>
      rw [charge,charge]
      exact congrArg (_ + ·) (ih (Δ.att b.probe (fun i => b.port i ∘ j i))
        (fun i => j i ∘ Prod.fst) (fun i => z i ∘ Prod.fst))
    | inr a =>
      rw [charge,charge,same_raise Δ a.val hv z,ih]

end
end Erdos366.Literal
