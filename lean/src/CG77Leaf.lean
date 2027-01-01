import CG77Through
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
variable {B : β → Set (Fin (batch G) → 𝓞 E)}
    [∀ i, Fintype ↥(B i)] [∀ i, Nonempty ↥(B i)]
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)} {δ : 𝓞 E}
    {tag : β → Sector} {I : Sector} {t : Tree β Unit}
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {j : ∀ i, P i → Erdos366.ImageGate.Code B} {k : ∀ i, Q i → P i}
    {f : β → ℕ} {s : ℝ}

/-- The transformed assignment, before any reduction and with all
coefficients retained. -/
def argument (δ : 𝓞 E)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (B : β → Set (Fin (batch G) → 𝓞 E)) (l : β) (x : Erdos366.ImageGate.Code B) :=
  Erdos366.RingGate.vector (batch G) δ ((M l).mulVec (x l).val)

omit [IsGalois ℚ E] [NumberField E] in
theorem raw_local (ex : (letters Z.series tag (fun i => ↥(B i))).Ext Γ j) :
    Γ.Local (fun _ => background (fun i => ↥(B i)) tag) j ∧ AtZero Γ j :=
  (Erdos366.RawLetters.letters_iff (tag := tag) (A := fun i => ↥(B i))).mpr
    (letter_floor (Z := Z) (A := B) (tag := tag) ex)

omit [IsGalois ℚ E] [NumberField E] in
theorem reduced_stocks (tags : labels tag t)
    (ex : (letters Z.series tag (fun i => ↥(B i))).Ext Γ j) (ext : Γ.Ext Δ k)
    {F : Z.ι → Type} [∀ i, Finite (F i)] [∀ i, Ring (F i)]
    (φ : ∀ i, Extension (batch G) δ →+* F i) :
    Stocks Δ (fun l i a => φ i (argument δ M B l (j i (k i a)))) t := by
  apply stocks_pull (z := fun l i a => φ i (argument δ M B l (j i a))) _ ext
  refine pass_leaves (P := fun J n => J = tag n) ?_ tags
  intro J l h
  subst J
  obtain ⟨ty,z⟩ := letter_floor (Z := Z) (A := B) (tag := tag) ex l
  let g := fun i (a : ↥(B l)) => φ i (Erdos366.RingGate.vector (batch G) δ ((M l).mulVec a.val))
  refine ⟨?_,z.map g⟩
  filter_upwards [ty] with i ht
  exact fun _ _ eq => congrArg (g i) (ht eq)

end
end Erdos366.PortGate
