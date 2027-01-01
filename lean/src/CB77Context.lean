import CB77Precision
import CB77Attach
import UnderMarkers
namespace Erdos366.MarkerGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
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
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}
open Erdos366.CoordinateGate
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {β : Type} [Fintype β] {G : ℕ}

omit [IsGalois ℚ E] in
/-- A stack of actual marker readings in an extension of the original
letter context. Their supply persists under every later extension.
The cost of this stack is not estimated here. -/
theorem prepare (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (A : β → Set (Fin d → 𝓞 E)) [∀ i, Fintype ↥(A i)] [∀ i, Nonempty ↥(A i)]
    {tag : β → Sector} {t : Tree β Unit} (tags : labels tag t)
    {w : β → ℕ} (one : ∀ l, w l ≤ 1) (c lo hi : β → ℝ) (ε U : ℝ) :
    let Γ := letters Z.series tag (fun i => ↥(A i))
    ∃ (Q : Z.ι → Type) (_ : ∀ i, Fintype (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Ξ : Ctx Z.series Q) (j : ∀ i, Q i → ∀ l, ↥(A l)), Γ.Ext Ξ j ∧
    ∀ {R : Z.ι → Type} [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)]
      (Δ : Ctx Z.series R) (g : ∀ i, R i → Q i), Ξ.Ext Δ g →
      let a := sample Δ (fun i => j i ∘ g i)
      Leaves (fun B l => Marked Z ι σ (canonical Δ) B (w l) (c l)
        (lo l) (hi l) ε U (fun i r => a i r l)) t := by
  intro Γ
  let F := fun z : β × Fin d => Z.win (tag z.1) .id 0
    (rise 0 U (physical (c z.1) (lo z.1) (hi z.1) ε))
  let H := fun z => Erdos366.FreshGate.raw (F z)
  let read := fun (z : β × Fin d) (i : Z.ι) (a : ∀ l, ↥(A l)) =>
    Z.sec (branchOf (v := v) ι σ ((a z.1).val z.2)) i
  let S := Finset.univ.filter (fun z : β × Fin d => 0 < w z.1)
  obtain ⟨Q,fq,nq,Ξ,j,e,done⟩ := attach_many (X := Z.R) Γ H read S
  refine ⟨Q,fq,nq,Ξ,j,e,?_⟩
  intro R fr nr Δ g ex a
  have start := Ctx.assigns_base Z.series (X := fun _ => ∀ l, ↥(A l))
    (fun _ => background (fun i => ↥(A i)) tag)
  have coords := Erdos366.RawLetters.letters_iff (Γ := Δ)
    (A := fun i => ↥(A i)) (tag := tag) (f := fun i => j i ∘ g i)
  have floor := coords.mp ⟨start.1.ext (e.trans ex),start.2.ext (e.trans ex)⟩
  refine pass_leaves (P := fun B l => B = tag l) ?_ tags
  intro B l eq
  subst B
  obtain ⟨ht,hz⟩ := floor l
  constructor
  · have ty : (canonical Δ).Typed (tag l) (X := fun _ => ↥(A l)) (fun i r => a i r l) :=
      Internal.World.generic_typed (Γ := Δ) (X := fun _ => ↥(A l))
        (x := fun i r => j i (g i r) l) ht
    have atz : (canonical Δ).At (X := fun _ => ↥(A l)) 0 (fun i r => a i r l) :=
      Internal.World.generic_at (Γ := Δ) (X := fun _ => ↥(A l))
        (x := fun i r => j i (g i r) l) hz
    exact fun k => ⟨ty.map (fun _ b => b.val k),atz.map (fun _ b => b.val k)⟩
  intro pos
  refine ⟨le_antisymm (one l) pos,fun k => ?_⟩
  have supplied := (done (l,k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩)).ext ex
  have typed : Δ.Typed (tag l) (X := Z.R) (fun i r => read (l,k) i (j i (g i r))) := by
    filter_upwards [ht] with i h
    intro r s he
    exact congrArg (fun b : ↥(A l) => Z.sec (branchOf (v := v) ι σ (b.val k)) i) (h he)
  exact (Erdos366.FreshGate.realize (p := F (l,k)) typed).mpr supplied

end
end Erdos366.MarkerGate
