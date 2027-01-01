import AZ78Slope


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
variable {α : Type} {u : Ultrafilter α} {f : ℝ → Asymptotic u → Prop}
    {M L : ℝ} {x y : ℝ} {p q : Asymptotic u}

def Origin (f : ℝ → Asymptotic u → Prop) (R : ℝ) :=
  ∀ p, f 0 p → Asymptotic.const u R ≤ p

/-- Only the zero value needs a separate lower bound. The intercept of
the growth bound does not enter the output inequalities. -/
theorem Curve.two_prices (a : Curve f) {R Z : ℝ} (hz : 0 ≤ Z)
    (h : Growth f M L) (hl : 0 ≤ L) (b : Origin f R) :
    ∃ v w : ℝ, (∀ p, f Z p → Asymptotic.const u v = p) ∧
      (∀ p, f (2*Z) p → Asymptotic.const u w = p) ∧
      R-v ≤ L*Z ∧ w-v ≤ L*Z := by
  obtain ⟨p,hp,_⟩ := a.1 0
  obtain ⟨q,hq,eq⟩ := a.1 Z
  obtain ⟨r,hr,er⟩ := a.1 (2*Z)
  have h₀ := b p hp
  rw [← a.scalar h hp, Asymptotic.const_le] at h₀
  have left := a.lipschitz h hl hq hp
  have right := a.lipschitz h hl hq hr
  rw [zero_sub,abs_neg,abs_of_nonneg hz] at left
  rw [show 2*Z-Z=Z by ring,abs_of_nonneg hz] at right
  exact ⟨_,_,fun _ v => (a.scalar h hq).trans (eq _ v).symm,
    fun _ v => (a.scalar h hr).trans (er _ v).symm,
    (sub_le_sub h₀ (le_refl (Asymptotic.st q))).trans (le_trans (le_abs_self _) left),
    le_trans (le_abs_self _) right⟩

end
end Erdos366.GuardShift
