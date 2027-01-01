import SK1494Joint
import SK1493End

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
theorem comparison1494 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) (hc : 0 < C) (power : ℕ) (A₀ : ℝ) :
    ∀ᶠ g : ℕ in atTop, ∀ {β K N : Type} [Fintype β] [Fintype K] [Fintype N]
    [Nonempty K] [Nonempty N] {δ : 𝓞 E} {tag : β → Sector} {I : Sector}
    {t : Tree β Unit} {c : β → ℝ}
    (p : ℕ → Frame g δ K tag I t) (q : ℕ → Frame g δ N tag I t)
    (μ : ℕ → β → Multiplier E) (k : ℕ)
    (_hp : ∀ i < k, Added (μ i) (p i) (p (i+1)))
    (_hq : ∀ i < k, Added (μ i) (q i) (q (i+1)))
    (_ht : Ordered I t) (_lab : labels tag t)
    (_hd : depth t ≤ D₀) (_centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius g) (rootSector t))
    (_pos : ∀ i, 0 < c i)
    (a : ℕ → ℕ) (V₀ : ℝ) (R : ℕ → List (Entry β E))
    (x : ℕ → K → List (Entry β E)) (y : ℕ → N → List (Entry β E))
    (_slot : ∀ i < k, Erdos366.RunFactors.Slot g V₀ (a i) (R i) (μ i))
    (_l₀ : ∀ i < k, Erdos366.RunFactors.Layout g C n tag t c (a i) (x i) (R i))
    (_l₁ : ∀ i < k, Erdos366.RunFactors.Layout g C n tag t c (a i) (y i) (R i))
    (_hx : ∀ i < k, ∀ j, x (i+1) j = x i j ++ R i)
    (_hy : ∀ i < k, ∀ j, y (i+1) j = y i j ++ R i)
    (_sz₀ : ∀ i < k, Sized (C*(g:ℝ)^r) (p i))
    (_sz₁ : ∀ i < k, Sized (C*(g:ℝ)^r) (q i))
    (order : List (K ⊕ N)) (_all : ∀ i, i ∈ order)
    (_size : order.length = Fintype.card (K ⊕ N))
    {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
    (support : Set ℕ) (_outside : ∀ i < k, a i ∉ support)
    (_kind : ∀ i, Output E support (W i))
    (φ : ∀ i, ((K ⊕ N) → Extension (batch g) δ) →ₗ[𝓞 E] W i)
    (h : Λ → ℝ) (_hh : ∀ i, 0 ≤ h i ∧ h i ≤ testTop g) (l : List Λ),
    k ≤ g^power →
    let P := fun i => Erdos366.UniformStep.price Z
      (observe (pairFrame1494 (p i) (q i)) order φ h l c (Sum.elim (x i) (y i)))
    P 0 ≤ P k + 9 / (2*(g:ℝ)^A₀) := by
  filter_upwards [uniform_level repr hc D₀ n r power A₀] with g rate
  intro β K N _ _ _ _ _ δ tag I t c p q μ k hp hq ht lab hd center pos a V₀ R x y slot l₀ l₁ hx hy sz₀ sz₁ order hall
    size Λ W _ _ support outside kind φ h hh l hk P
  obtain ⟨F,hF,he⟩ := history1494 p q μ k hp hq ht lab hd center pos a V₀ R x y slot l₀ l₁
    hx hy sz₀ sz₁ order hall size support outside kind φ h hh l
  have hbound := (rate k hk F hF).2
  rw [he 0 (Nat.zero_le _) Z,he k le_rfl Z] at hbound
  exact hbound


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.comparison1494
