import CO11Gate
namespace Erdos366.LinearGate
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice Erdos366.Projection
open Erdos366.MixedGate Erdos366.RemovalGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open scoped Classical
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u} {β : Type}
    {I J B C : Sector} {r H : ℝ} {t : Tree β Unit}

variable {O A : Type} [CommRing O] [AddCommGroup A] [Module O A]

/-- Even if a leaf occurs twice, multiplication by its contribution is
injective a second time. No unit is assumed on the circuit quotient. -/
theorem cancel_weight {p : ℕ} (hp : Function.Injective (fun x : A => p • x))
    (m : β → O) (dv : ∀ l, m l ∣ (p : O)) (t : Tree β Unit) :
    Function.Injective (fun x : A => weight m t • x) := by
  induction t with
  | leaf B l =>
    intro x y eq
    change m l • x = m l • y at eq
    obtain ⟨a,h⟩ := dv l
    apply hp
    change p • x = p • y
    rw [← Nat.cast_smul_eq_nsmul O p x,← Nat.cast_smul_eq_nsmul O p y,h,
      mul_comm,mul_smul,mul_smul,eq]
  | node _ _ l k il ik =>
    intro x y e
    simp only [weight,mul_smul] at e
    exact ik (il e)

def Allowed (p : ℕ) (A : Type) [AddCommGroup A] :=
  Function.Injective (fun x : A => p • x)

theorem finite_target {p : ℕ} [Finite A] (cop : Nat.Coprime (Nat.card A) p) :
    Allowed p A := by
  exact (Nat.Coprime.nsmul_right_bijective (G := A) cop).1

theorem literal_target {p : ℕ} (hp : 0 < p) [IsDomain O] [CharZero O] :
    Allowed p O := by
  have h : (p:O) ≠ 0 := by exact_mod_cast hp.ne'
  intro x y e
  simp only [nsmul_eq_mul] at e
  exact mul_left_cancel₀ h e


end
end Erdos366.LinearGate
