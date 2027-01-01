import AZ78Rise


namespace Erdos366.GuardShift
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
open Erdos366.SharedEval

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {κ : Type} {F : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]

theorem raised_tap (T : Series u) (G : α → Type) [∀ i, Finite (G i)]
    [∀ i, AddCommGroup (G i)] (a s : ℝ) :
    ((Raw.tap (rise a)) : Raw T G).shift (rise s) = Raw.tap (rise (a+s)) := by
  simp [Raw.shift, Raw.tap, Raw.ofBody, rise, up_add]

theorem one_inc (Γ : Ctx T P) (x : ∀ i, P i → G i) (a s : ℝ) :
    (Γ.shift (rise s)).inc (Raw.tap (rise (a+s))) x = Γ.inc (Raw.tap (rise a)) x := by
  rw [← raised_tap, Ctx.inc_shift]

theorem one_att (Γ : Ctx T P) (x : ∀ i, P i → G i) (a s : ℝ) :
    (Γ.shift (rise s)).att (Raw.tap (rise (a+s))) x =
      (Γ.att (Raw.tap (rise a)) x).shift (rise s) := by
  rw [Ctx.shift_att]
  refine Ctx.ext rfl ?_
  funext i
  simp [Raw.shift,Raw.tap,Raw.ofBody,rise,up_add]

omit [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] in
theorem list_shift (x : ∀ j i, Q i → F j i) (q : List κ) (a : κ → ℝ)
    (Γ : Ctx T P) (l : ∀ i, P i → Q i) (s : ℝ) :
    sequential (asks T x q (fun j => a j+s)) (Γ.shift (rise s)) l =
    sequential (asks T x q a) Γ l := by
  induction q generalizing P with
  | nil => rfl
  | cons k q ih =>
    change (Γ.shift (rise s)).inc (Raw.tap (rise (a k+s))) (fun i => x k i ∘ l i) +
        sequential (asks T x q (fun j => a j+s))
          ((Γ.shift (rise s)).att (Raw.tap (rise (a k+s))) (fun i => x k i ∘ l i)) _ =
      Γ.inc (Raw.tap (rise (a k))) (fun i => x k i ∘ l i) +
        sequential (asks T x q a) (Γ.att (Raw.tap (rise (a k))) (fun i => x k i ∘ l i)) _
    rw [one_inc,one_att]
    exact congrArg (_ + ·) (ih (Γ.att (Raw.tap (rise (a k))) (fun i => x k i ∘ l i))
      (fun i => l i ∘ Prod.fst))

end
end Erdos366.GuardShift
