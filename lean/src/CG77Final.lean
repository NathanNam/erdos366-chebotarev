import CG77Family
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

/-- Given a common starting context, each of its packets uses one
literal output for all bounded prices and every supported marker jet.
The chosen subfamily also keeps both properties, including repetitions. -/
theorem installed_jets [Nonempty μ] (ord : Ordered I t) (tags : labels tag t)
    (down : Downward G t f) (hs : 0 ≤ s)
    (lg : 4 ≤ Real.log G) (hb : 0 < batch G) (dep : depth t ≤ D)
    (center : Centered (radius G) (rootSector t))
    (ex : ∀ a, (letters Z.series tag (fun i => ↥(B a i))).Ext Γ (j a))
    {Y : μ → Type} [∀ a, Fintype (Y a)] [∀ a, Nonempty (Y a)]
    {V : ∀ a, Env (Y a)} {p : ∀ a, Path (background (fun i => ↥(B a i)) tag) (V a)}
    {r : μ → Design} {o : ∀ a, Y a → Vec (Fin (batch G) × Index E)}
    (la : ∀ a, Layout I (slack G) (cap t G)
      (fun _ => Erdos366.QuotientTerm.coordinates (table hb (δ a) (frame E)))
      (r a) (Erdos366.ImageGate.inputs (M a) (B a)) t (p a) (o a)) :
    let u := fun a => Set.range (table hb (δ a) (frame E) ∘ o a)
    let z := based hb δ M B j
    let S := s * (batch G : ℝ) * (rootSector t).mass
    (0 ≤ S ∧ (0 < s → 0 < S)) ∧
    ∃ (Q : Z.ι → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx Z.series Q) (k : ∀ i, Q i → P i) (y : ∀ a i, Q i → Extension (batch G) (δ a)),
      Erdos366.OmitGate.Installed Γ I z t D (finrank ℚ E) G s u Δ k y ∧
      MarkedFamily Z B M tag f I t s hb Γ j Δ k y ∧
      ∀ {ρ : Type} [Fintype ρ] [Nonempty ρ] (σ : ρ → μ),
        ∃ (W : Z.ι → Type) (_ : ∀ i, Finite (W i)) (_ : ∀ i, Nonempty (W i))
          (Ξ : Ctx Z.series W) (l : ∀ i, W i → P i)
          (w : ∀ b i, W i → Extension (batch G) (δ (σ b))),
          Erdos366.OmitGate.Installed (R := fun b => Extension (batch G) (δ (σ b)))
            Γ I (fun b => z (σ b)) t D (finrank ℚ E) G s (fun b => u (σ b)) Ξ l w ∧
          MarkedFamily Z (fun b => B (σ b)) (fun b => M (σ b)) tag f I t s hb
            Γ (fun b => j (σ b)) Ξ l w ∧
          Comparisons Γ I z t D (finrank ℚ E) G s Δ k y σ Ξ l w ∧
          Erdos366.DualGate.Direct t D (finrank ℚ E) G s Δ k y σ Ξ l w := by
  intro u z S
  let g := fun a n (b : ↥(B a n)) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((M a n).mulVec b.val ij.1) ij.2
  choose y₀ h₀ using fun a => finite_bounds (g a)
  have hk : Fintype.card (Fin (batch G) × Index E) = batch G * finrank ℚ E := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact congrArg (batch G * ·)
      ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))
  have loc := fun a => raw_local (Z := Z) (B := B a) (tag := tag) (ex a)
  obtain ⟨pos,Q,fq,nq,Δ,k,y,ins,rest⟩ :=
    Erdos366.DualGate.dual_uniform (Γ := Γ) (R := fun a => Extension (batch G) (δ a))
      (ι := fun _ => Fin (batch G) × Index E) (X := fun a => Erdos366.ImageGate.Code (B a))
      (A := fun a => background (fun i => ↥(B a i)) tag)
      (B := V) (p := p) (v := o) (r := r) (a₀ := y₀)
      (x := fun a => Erdos366.ImageGate.inputs (M a) (B a))
      (Erdos366.Precision106.model_sequence Z) ord (fun a => table hb (δ a) (frame E)) j la
      (fun a => tagged_inputs tags (g a) (h₀ a)) (fun a => (loc a).1)
      (fun a => (loc a).2) lg finrank_pos hb dep center (fun _ => hk) hs
  refine ⟨pos,Q,fq,nq,Δ,k,y,ins,from_install (δ := δ) (M := M) hb hs ord tags down ex ins,?_⟩
  intro ρ _ _ σ
  obtain ⟨W,fw,nw,Ξ,l,w,sub,cmp,dir⟩ := rest σ
  exact ⟨W,fw,nw,Ξ,l,w,sub,from_install (δ := fun b => δ (σ b))
    (M := fun b => M (σ b)) (B := fun b => B (σ b)) (j := fun b => j (σ b))
    hb hs ord tags down (fun b => ex (σ b)) sub,cmp,dir⟩

end
end Erdos366.PortGate
