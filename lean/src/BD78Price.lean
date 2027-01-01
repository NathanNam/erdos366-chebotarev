import BD78Table
import BD78Compare

namespace Erdos366.DoubleGate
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
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B J : Sector} {V : Type} {v : V} {d : Fin 3 → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : Fin 3 → ℝ} {tag : Fin 3 → Sector}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {y : ∀ i, P i → Board k (R i)} {z : ∀ i, P i → R i} {w : ∀ i, P i → F i}
variable [Fintype V] [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

theorem two_prices (ext : (warm T tag A d |s| s).Ext Γ e)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I (branch tag B J)) (cap : Limits (branch tag B J) c k K D ε ρ)
    (hd : ∀ b u, (d b u:ℝ) ≤ D) (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (one : liftsAt d f v)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i r, q i r = 0 ↔ t i ∣ r)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    (hy : Follows Γ I B (fun i => panel k f i ∘ e i) y)
    (hr : Follows Γ I J (outR k t f e y) z) (hf : Follows Γ I J (outF k q v f e y) w) :
    Covered Γ (GateExpansion.bill h k K s) z w ∧
    EqualPrice Γ (ticket T z (GateExpansion.bill h k K s))
      (ticket T w (GateExpansion.bill h k K s)) := by
  have taps := input_taps ext (hz.trans hs) cap hd hlen one
  have ce : Covered Γ (GateExpansion.bill h k K s) z w := by
    refine ⟨fun i => injectTop q t k sur md last zero i,injective_top sur md last zero,?_⟩
    apply reflect_tap.mp
    exact compare_root (u₁ := port Γ y) (z := port Γ z) (w := port Γ w) hz hs ep eh ho cap
      sur md last zero hlen taps (hy.2 Γ.ext_refl) (hr.2 Γ.ext_refl) (hf.2 Γ.ext_refl)
  exact ⟨ce,equal_after_correction ce⟩

end
end Erdos366.DoubleGate
