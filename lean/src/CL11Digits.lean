import CL11Atom
namespace Erdos366.DigitPrice
open Erdos366.MixedGate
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
open Erdos366.RemovalGate Erdos366.DualGate

variable {α : Type} {u : Ultrafilter α} {β : Type}

/-- Digits are independent across packets, leaves and coordinates.
Within a leaf the whole vector has the same sector. -/
abbrev Box (κ : Type) (b : ℕ) (R : β → Type) := κ → ∀ l, Fin b → R l

def fieldOf (κ : Type) [Fintype κ] (b : ℕ) [Fintype β] (tag : β → Sector)
    (R : β → Type) [∀ l, Fintype (R l)] [∀ l, AddCommGroup (R l)] :
    Env (Box κ b R) :=
  Env.pi fun _ => Env.pi fun l => Env.atom (tag l) (Fin b → R l)

def zeroDigits (T : Series u) (κ : Type) [Fintype κ] (b : ℕ) [Fintype β]
    (tag : β → Sector) (R : β → Type)
    [∀ l, Fintype (R l)] [∀ l, AddCommGroup (R l)] :=
  Ctx.base T (X := fun _ => Box κ b R) (fun _ => fieldOf κ b tag R)

def observeDigits (T : Series u) (κ : Type) [Fintype κ] (b : ℕ) [Fintype β]
    (R : β → Type) [∀ l, Fintype (R l)] [∀ l, AddCommGroup (R l)] (h : ℝ) :
    Request T (fun _ => Box κ b R) :=
  ⟨fun _ => Box κ b R,Raw.tap (fun _ => up h),fun _ => id⟩

def digitAmount (κ : Type) [Fintype κ] (b : ℕ) [Fintype β]
    (tag : β → Sector) (R : β → Type) [∀ l, Fintype (R l)] (h : ℝ) :=
  (Fintype.card κ : ℝ) * b * h * ∑ l, (tag l).mass * Real.log (Fintype.card (R l))

theorem full_price (T : Series u) (κ : Type) [Fintype κ] (b : ℕ) [Fintype β]
    (tag : β → Sector) (R : β → Type)
    [∀ l, Fintype (R l)] [∀ l, AddCommGroup (R l)] {h : ℝ} (hh : 0 ≤ h) :
    let p := observeDigits T κ b R h
    (zeroDigits T κ b tag R).inc p.probe p.port =
      Asymptotic.const u (digitAmount κ b tag R h) := by
  change (zeroDigits T κ b tag R).inc (Raw.tap (fun _ => up h)) (fun _ => id) = _
  rw [Ctx.inc_tap]
  unfold zeroDigits
  rw [Ctx.price_base,sub_zero]
  change (raised T (fieldOf κ b tag R) h).price = _
  unfold fieldOf digitAmount
  simp only [raised_pi,raised_atom T _ _ hh,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Real.log_pow,← map_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply congrArg (Asymptotic.const u)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring
end
end Erdos366.DigitPrice
