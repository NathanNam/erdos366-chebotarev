import SK1494Layout
import SK1494Runs

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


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

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts

variable {β K N X Y U V : Type} [Fintype β] [Fintype K] [Fintype N]
  [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]
  [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V]
  {tag : β → Sector} {A : Env X} {A' : Env U} {B : Env Y} {B' : Env V}
  {I : Sector} {t : Tree β Unit} {δ : 𝓞 E}
  {j : Y → X} {j' : V → U} {b : Family Y} {b' : Family V}
  {z : Y → K → Extension (batch G) δ} {z' : V → N → Extension (batch G) δ}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A} {ds' : N → Erdos366.TwoCuts.Leaves E G tag A'}

open Erdos366.UniformStep
open Erdos366.MarkerFee

variable [Nonempty K] [Nonempty N]

open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open OAI.NumberTheory.Beal.Profile
open scoped NumberField

variable {C : ℝ} {D₀ r n : ℕ} {c : β → ℝ}

omit [IsGalois ℚ E] in
theorem history1494
    (p : ℕ → Frame G δ K tag I t) (q : ℕ → Frame G δ N tag I t)
    (μ : ℕ → β → Multiplier E) (k : ℕ)
    (hp : ∀ i < k, Added (μ i) (p i) (p (i+1)))
    (hq : ∀ i < k, Added (μ i) (q i) (q (i+1)))
    (ht : Ordered I t) (lab : labels tag t)
    (hd : depth t ≤ D₀) (centered : Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (pos : ∀ i, 0 < c i)
    (a : ℕ → ℕ) (V₀ : ℝ) (R : ℕ → List (Entry β E))
    (x : ℕ → K → List (Entry β E)) (y : ℕ → N → List (Entry β E))
    (slot : ∀ i < k, Erdos366.RunFactors.Slot G V₀ (a i) (R i) (μ i))
    (l₀ : ∀ i < k, Erdos366.RunFactors.Layout G C n tag t c (a i) (x i) (R i))
    (l₁ : ∀ i < k, Erdos366.RunFactors.Layout G C n tag t c (a i) (y i) (R i))
    (hx : ∀ i < k, ∀ j, x (i+1) j = x i j ++ R i)
    (hy : ∀ i < k, ∀ j, y (i+1) j = y i j ++ R i)
    (sz₀ : ∀ i < k, Sized (C*(G:ℝ)^r) (p i))
    (sz₁ : ∀ i < k, Sized (C*(G:ℝ)^r) (q i))
    (order : List (K ⊕ N)) (all : ∀ i, i ∈ order)
    (size : order.length = Fintype.card (K ⊕ N))
    {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
    (support : Set ℕ) (outside : ∀ i < k, a i ∉ support)
    (kind : ∀ i, Output E support (W i))
    (φ : ∀ i, ((K ⊕ N) → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (h : Λ → ℝ) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ testTop G) (l : List Λ) :
    ∃ F : ℕ → Erdos366.UniformStep.Stage E G, History C D₀ n r k F ∧
      ∀ i ≤ k, ∀ {v : FinPlace E} (Z : ScaledModel v 0),
        Erdos366.UniformStep.price Z (F i) = Erdos366.UniformStep.price Z
          (observe (pairFrame1494 (p i) (q i)) order φ h l c (Sum.elim (x i) (y i))) := by
  obtain ⟨f,_,hc,ha⟩ := run1494 p q μ k hp hq
  refine ⟨fun i => observe (f i) order φ h l c (Sum.elim (x i) (y i)),?_,?_⟩
  · intro i hi
    have ht' : Sum.elim (x (i+1)) (y (i+1)) =
        fun j => Sum.elim (x i) (y i) j ++ R i := by
      funext j
      cases j with
      | inl j => exact hx i hi j
      | inr j => exact hy i hi j
    dsimp only
    rw [ht']
    exact advance_test ht lab hd centered pos (slot i hi) (pairLayout1494 (l₀ i hi) (l₁ i hi))
      (ha i hi) (sameSize1494 (hc i hi.le) (pairSize1494 (sz₀ i hi) (sz₁ i hi)))
      order all size support (outside i hi) kind φ h hh l
  · intro i hi v Z
    exact samePrice1494 (hc i hi) Z order φ h l c _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.history1494
