import CG77Marked
namespace Erdos366.PortGate
open Erdos366.OmitGate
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

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
open Erdos366.ImageGate
open OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation (Chart)
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J : ℕ}
open Erdos366.CoordinateGate
open Erdos366.MarkerGate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.BaseChange Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof Erdos366.ShadowHeight
open Erdos366.TapPrice Erdos366.Projection Erdos366.ImageGate Erdos366.SameGate
open Erdos366.DigitMotion (letters)
open Erdos366.BillGate Erdos366.UnderMarkers
open scoped Classical
set_option maxRecDepth 7500
variable {β : Type} [Fintype β] {G : ℕ}
open Erdos366.ReplaceGate (Held)
open Erdos366.FreshGate (raw)
open Module
set_option maxHeartbeats 5200000
variable {μ : Type} [Fintype μ]
    {B : μ → β → Set (Fin (batch G) → 𝓞 E)}
    [∀ a i, Fintype ↥(B a i)] [∀ a i, Nonempty ↥(B a i)]
    {M : μ → β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)} {δ : μ → 𝓞 E}
    {tag : β → Sector} {I : Sector} {t : Tree β Unit}
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {j : ∀ a i, P i → Erdos366.ImageGate.Code (B a)} {k : ∀ i, Q i → P i}
    {f : β → ℕ} {s : ℝ} {D : ℕ}

/-- The input and output rings use the same integral basis as the layout. -/
def based (hb : 0 < batch G) (δ : μ → 𝓞 E)
    (M : μ → β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (B : μ → β → Set (Fin (batch G) → 𝓞 E)) {α : Type} {P : α → Type}
    (j : ∀ a i, P i → Erdos366.ImageGate.Code (B a)) :=
  fun a n i w => table hb (δ a) (frame E) (Erdos366.ImageGate.inputs (M a) (B a) n (j a i w))

def MarkedFamily (Z : ScaledModel v κ)
    (B : μ → β → Set (Fin (batch G) → 𝓞 E))
    (M : μ → β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (tag : β → Sector) (f : β → ℕ) (I : Sector) (t : Tree β Unit)
    (s : ℝ) (hb : 0 < batch G)
    {P Q : Z.ι → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx Z.series P) (j : ∀ a i, P i → Erdos366.ImageGate.Code (B a))
    (Δ : Ctx Z.series Q) (k : ∀ i, Q i → P i)
    (y : ∀ a i, Q i → Extension (batch G) (δ a)) : Prop :=
  ∀ a, Through (canonical Δ) I t
    (fun n => port Δ (fun i c => argument (δ a) (M a) (B a) n (j a i (k i c))))
    (port Δ (y a)) (s*marker G) ∧ Carries Z (B a) tag f t s hb Γ (j a) Δ (y a)

theorem from_install (hb : 0 < batch G) (hs : 0 ≤ s)
    (ord : Ordered I t) (tags : labels tag t) (down : Downward G t f)
    (ex : ∀ a, (letters Z.series tag (fun i => ↥(B a i))).Ext Γ (j a))
    {U : ∀ a, Set (Extension (batch G) (δ a))}
    {y : ∀ a i, Q i → Extension (batch G) (δ a)}
    (ins : Erdos366.OmitGate.Installed Γ I (based hb δ M B j) t D (finrank ℚ E) G s U Δ k y) :
    MarkedFamily Z B M tag f I t s hb Γ j Δ k y := by
  intro a
  have r := ins.2.1 a
  have eq : (fun n i => based hb δ M B j a n i ∘ k i) =
      (fun n i c => argument (δ a) (M a) (B a) n (j a i (k i c))) := by
    funext n i c
    exact matrix_read (δ := δ a) (M := M a) hb (j a i (k i c)) n
  rw [eq] at r
  exact same_output hb hs ord tags down (ex a) ins.1 r

end
end Erdos366.PortGate
