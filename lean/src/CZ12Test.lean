import CZ12Build

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.SourceCost Erdos366.UniformStep

open Erdos366.PacketCosts
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField

variable {β K : Type} [Fintype β] [Fintype K] [Nonempty K]
  {G : ℕ} {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {t : Tree β Unit}

variable {v : FinPlace E} {L : ScaledModel v 0} {k D n s d : ℕ} {C V : ℝ}
  {c : β → ℝ} {lists : ℕ → K → List (Entry β E)}
  {ps : Fin k → ℕ} {additions : Fin k → List (Entry β E)}
  {m : Fin k → β → Multiplier E} {q : ℕ → Frame G δ K tag I t}

/-- The full sequence can be used for every admissible common test. -/
theorem test_history (ht : Ordered I t) (lab : labels tag t)
    (hd : depth t ≤ D) (centered : Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (pos : ∀ i, 0 < c i) (one : 1 ≤ V)
    (cap : 2*V*((k:ℝ)+1) ≤ C*(G:ℝ)^s)
    (slots : ∀ j, Slot G V (ps j) (additions j) (m j))
    (layout : ∀ j, Layout G C n tag t c (ps j) (lists j.val) (additions j))
    (append : ∀ j : Fin k, lists (j.val+1) = fun a => lists j.val a ++ additions j)
    (sizes : ∀ j ≤ k, Sized (2*V*((j:ℝ)+1)) (q j))
    (links : ∀ j : Fin k, Added (m j) (q j.val) (q (j.val+1)))
    (order : List K) (all : ∀ a, a ∈ order) (size : order.length = Fintype.card K)
    {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
    (support : Set ℕ) (outside : ∀ j, ps j ∉ support) (kind : ∀ i, Output E support (W i))
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (depths : Λ → ℝ) (hh : ∀ i, 0 ≤ depths i ∧ depths i ≤ testTop G) (l : List Λ) :
    History C D n s k (fun j => observe (q j) order φ depths l c (lists j)) := by
  intro i hi
  let j : Fin k := ⟨i,hi⟩
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi.le
  have cap' : 2*V*((i:ℝ)+1) ≤ C*(G:ℝ)^s :=
    (mul_le_mul_of_nonneg_left (add_le_add_left hi' _) (by linarith only [one])).trans cap
  have h := advance_test ht lab hd centered pos (slots j) (layout j) (links j)
    (enlarge_size (sizes i hi.le) cap') order all size support (outside j) kind φ depths hh l
  rw [← append j] at h
  exact h

end
end Erdos366.RunFactors
