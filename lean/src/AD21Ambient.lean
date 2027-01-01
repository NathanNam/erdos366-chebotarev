import AD21Shared

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

variable (pos : β → Fin m) {α : Type} [Fintype α] (x : Fin m → α)

local notation "X" => (fun _ : Z.ι => α → ModO E (p^L))
local notation "S" => (select x (ModO E (p^L)))
local notation "Jₓ" => Prefix.joined Z I e L d b H U (x ∘ pos) (fun _ => A)
  (fun _ => g) (fun _ => q) (fun i => [i])

theorem add_unused (hx : Function.Injective x) (ht : 0 ≤ t)
    (s : ℕ) (he : Dead Z I A e g q L d b U H (unitRows E pos) t s) :
    (Jₓ ⊓ Probe.tap (up (b+t))).pull (up b) (times X (p^s)) ≤ Probe.tap (up b) := by
  have hh : ∀ z ∈ I, temp z (up b) ≤ temp z (up (b+t)) := by simp [ht]
  rw [← joined_select,project_meet I (up b) (up (b+t)) S _ (select_onto x _ hx)
    (joint_floor Z I A e g q L d b U H (unitRows E pos)) hh,times_natural]
  unfold Dead at he
  exact (Probe.pull_mono _ he).trans_eq (Probe.pull_tap _ _)

/-- The cutoff comes before the larger tuple, precision, root,
sector and depth. The ambient list can include any unused inputs. -/
def DigitBound (k : ℕ) : Prop :=
  ∀ H : ℝ, 0 ≤ H → ∀ L d : ℕ, FitsAt A q H L d →
  ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ {α : Type} [Fintype α] (x : Fin m → α), Function.Injective x →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ k,
    (Prefix.joined Z I e L d b H U (x ∘ pos) (fun _ => A)
      (fun _ => g) (fun _ => q) (fun i => [i]) ⊓ Probe.tap (up (b+t))).pull (up b)
        (times (fun _ => α → ModO E (v.resPrime.val^L)) (v.resPrime.val^s)) ≤ Probe.tap (up b)

theorem ambient_digits [Fintype β] (h : Separate A g pos) (ht : 0 ≤ t) :
    ∃ k : ℕ, 0 < k ∧ DigitBound A e g q t pos k := by
  obtain ⟨k,hk,hh⟩ := uniform_digits A e g q (unitRows E pos) t (unit_free A e g pos h) ht
  refine ⟨k,hk,?_⟩
  intro H hH L d hf κ Z I hκ α f x hx b U hu s hs
  exact add_unused Z I A e g q L d b U H t pos x hx ht s (hh H hH L d hf Z I hκ b U hu s hs)

end
end Erdos366.Depth
