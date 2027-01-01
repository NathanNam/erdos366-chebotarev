import CU11Marker
import CU11Scale
import CU11Widths
namespace Erdos366.MarkerFee
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open scoped Classical BigOperators
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Tensor
open Module Erdos366.FixedTaps WindowPrice
open Erdos366.BillIdentity Erdos366.PacketFamily
open Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.LeafScale
open Erdos366.ShadowGate Erdos366.RestoreGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {E X β K : Type} [Field E] [NumberField E]
    {G n q : ℕ} {A : Env X} {R₀ : K → List (Entry β E)}
    {tag : β → Sector} {c : β → ℝ} {ε ω M H w : ℝ}

section Shapes
variable [Fintype β]

variable {Y : Type} {B : Env Y} {j : Y → X}

/-- The original coordinates, before enlarging the alphabets or
choosing either a projection or a laboratory. -/
def Heights (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (R₀ : K → List (Entry β E)) (H : ℝ) : Prop :=
  ∀ a, ∀ r ∈ R₀ a, ∀ (x : X) (i : Fin (batch G)) (σ : E →+* ℂ),
    ‖σ (((ds a).f x r.leaf).val i)‖ ≤ Real.exp H

theorem of_alphabets {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
    (h : ∀ a, ∀ r ∈ R₀ a, (ds a).a r.leaf ≤ H) : Heights ds R₀ H := by
  intro a r hr x i σ
  exact ((ds a).hl _ ((ds a).f x r.leaf) i σ).trans (Real.exp_le_exp.mpr (h a r hr))

theorem pull_heights {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
    (loc : B.Local A j) (pos : ∀ l, 0 < c l)
    (width : Widths G R₀ [] c ε) (ht : Heights ds R₀ H) :
    Small (Erdos366.TwoCuts.plan ds loc pos width) H :=
  fun a r hr y i σ => ht a r hr (j y) i σ

end Shapes

variable {Y : Type} {B : Env Y}
variable [Fintype K] [Nonempty K] [Finite Y] [Nonempty Y] {v : FinPlace E} {ξ : ℝ}

/-- Normalized fee at an actual place. The output test O may
contain any number of taps at any depths. -/
theorem normalized_fee (p : Plan B G tag c ε R₀ []) (order : List K)
    (size : order.length = Fintype.card K) (O : Test E B) (taps : O.Taps)
    (hω : 0 < ω) (hM : 0 < M) (hξ : ξ = M * Real.exp ((G:ℝ)/2))
    (he : 0 ≤ ε) (hH : 0 ≤ H) (hw : 0 < w)
    (sizes : Small p H) (long : Long R₀ w)
    (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (growth : Growth n G v.resPrime.val ω tag ε R₀) :
    ξ * ((O + tests (p.marks order)).fee / v.place.weight) /
      ((Fintype.card K:ℝ) * batch G * ω) ≤
      (finrank ℚ E:ℝ) * limit H w * (G:ℝ)^(2*n) * Real.exp (-(G:ℝ)/2) := by
  have h := fee_marks p order O taps hω hM he hH hw sizes long sep growth
  rw [size] at h
  exact cancel_units hM hξ v.place.weight_pos (weight_inverse v)
    (mul_pos (mul_pos (by exact_mod_cast Fintype.card_pos)
      (Erdos366.LeafScale.batch_pos G)) hω) (limit_nonneg hH hw) h

end
end Erdos366.MarkerFee
