import CG77Leaf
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

/-- All tests are chosen after the installation. The same output must
work for every supported entry in any register loaded in Γ. -/
def Carries (Z : ScaledModel v κ) (B : β → Set (Fin (batch G) → 𝓞 E))
    (tag : β → Sector) (f : β → ℕ) (t : Tree β Unit) (s : ℝ) (hb : 0 < batch G)
    {P Q : Z.ι → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx Z.series P) (j : ∀ i, P i → Erdos366.ImageGate.Code B)
    (Δ : Ctx Z.series Q) (y : ∀ i, Q i → Extension (batch G) δ) : Prop :=
  ∀ (ι : E →+* ℂ_[v.resPrime]) (R : List (Entry β E)),
    Loaded Z ι B tag (fun i => 1/(2:ℝ)^f i) (Real.exp (-((Real.log G)^2))) R Γ j →
    0 < κ → ∀ (σ : E ≃ₐ[ℚ] E) (a b U : ℝ) (w : β → ℕ),
      0 < a → a ≤ b → 0 ≤ U → U ≤ s*marker G →
      Supports R σ w a b U →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : ℕ, max 1 (total w t) + n - 1 ≤ L →
        (∃ m : ℕ, L < m ∧ n ≤ v.resPrime.val^(m-L)) ∧
        ∀ m : ℕ, L < m → n ≤ v.resPrime.val^(m-L) → ∀ l,
          (canonical Δ).Has (arithmetic Z (rootSector t) ι σ 0 (total w t) L m
            (rise 0 (U/3^depth t) (Icc (a/κ) (b/κ))))
            (fun i o => modO (v.resPrime.val^L) (coeff hb δ l (port Δ y i o)))

theorem same_output (hb : 0 < batch G) (hs : 0 ≤ s)
    (ord : Ordered I t) (tags : labels tag t) (down : Downward G t f)
    (ex : (letters Z.series tag (fun i => ↥(B i))).Ext Γ j) (ext : Γ.Ext Δ k)
    {V : Set (Extension (batch G) δ)} {y : ∀ i, Q i → Extension (batch G) δ}
    (r : Realized Δ I (fun n i a => argument δ M B n (j i (k i a))) t (s*marker G) V y) :
    Through (canonical Δ) I t (fun n => port Δ (fun i a => argument δ M B n (j i (k i a))))
      (port Δ y) (s*marker G) ∧ Carries Z B tag f t s hb Γ j Δ y := by
  have height : 0 ≤ s*marker G := by unfold marker; positivity
  have through : Through (canonical Δ) I t
      (fun n => port Δ (fun i a => argument δ M B n (j i (k i a)))) (port Δ y) (s*marker G) := by
    refine realized_through (Erdos366.Precision106.model_sequence Z) ord height ?_ r
    intro F _ _ φ
    exact reduced_stocks (δ := δ) (M := M) tags ex ext φ
  refine ⟨through,?_⟩
  intro ι R loaded hk σ a b U w ha hab hu hU support
  let _ : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite _
  obtain ⟨lo,hi,cover,marked⟩ :=
    select_markers (Z := Z) (A := B) (tag := tag) (c := fun i => 1/(2:ℝ)^f i)
      ex (fun i => by positivity) tags loaded ha hab hu support Δ k ext
  have ty : (canonical Δ).Typed (rootSector t) (port Δ y) :=
    Internal.World.generic_typed (Γ := Δ) (x := y) r.1
  have bound : U/3^depth t ≤ s*marker G :=
    (div_le_self hu (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hU
  exact marked_coordinates (M := M) (hd := hb) (z := port Δ y) hk ha hab hu bound
    ord down cover marked ty through

end
end Erdos366.PortGate
