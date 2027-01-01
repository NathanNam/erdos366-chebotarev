import CO11Mixed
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
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Γ : Ctx T P} {Δ : Ctx T Q}
    {j : ∀ i, Q i → P i} {F : Type} [CommRing F] [Finite F]

variable {O R K : Type} [CommRing O] [AddCommGroup R] [Module O R]

/-- The output correction is available before choosing a target. Each
test may use all packets. Both taps in the implication use the same map. -/
def Recovers (Γ : Ctx T P) (p : ℕ) (a : O) (h : ℝ) (x y : ∀ i, P i → K → R) :=
  Γ.At (X := fun _ => K → R) (fun _ => up h)
      (fun i w => y i w - a • x i w) ∧
    ∀ (A : Type) [AddCommGroup A] [Module O A], Allowed p A →
      ∀ (φ : (K → R) →ₗ[O] A) (r : ℝ), 0 ≤ r → r ≤ h →
      Γ.At (X := fun _ => A) (fun _ => up r) (fun i b => φ (y i b)) →
      Γ.At (X := fun _ => A) (fun _ => up r) (fun i b => φ (x i b))

theorem all_maps [Finite K] {p : ℕ} (m : β → O) (dv : ∀ l, m l ∣ (p : O))
    {x y : ∀ i, P i → K → R}
    (d : ∀ k, Γ.At (X := fun _ => R) (fun _ => up H)
      (fun i b => y i b k - weight m t • x i b k)) :
    Recovers Γ p (weight m t) H x y := by
  have tot : Γ.At (X := fun _ => K → R) (fun _ => up H)
      (fun i w => y i w - weight m t • x i w) :=
    (Ctx.at_pi (X := fun _ _ => R)).mpr d
  refine ⟨tot,?_⟩
  intro A _ _ ok φ r _ hr
  exact recover_test m dv tot ok φ hr


end
end Erdos366.LinearGate
