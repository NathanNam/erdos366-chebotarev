import CH77List
namespace Erdos366.LoadGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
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
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {β : Type} {G : ℕ}
open Erdos366.ReplaceGate (Held)
open Erdos366.FreshGate (raw)

open Erdos366.RegisterGate
variable {μ : Type} {P : Z.ι → Type}

variable {B : μ → β → Set (Fin d → 𝓞 E)} {tag : β → Sector}
    {c : β → ℝ} {ε : ℝ} {e : μ → E →+* ℂ_[v.resPrime]}
    {R₀ R : μ → List (Entry β E)}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx Z.series P} {j : ∀ a i, P i → ∀ l, ↥(B a l)}
    [Fintype β] [∀ a i, Fintype ↥(B a i)] [∀ a i, Nonempty ↥(B a i)]

/-- Bound the one combined list. Each increment is taken after all
preceding requests, including those from *other* packets. -/
theorem ceiling (ex : ∀ a, (letters Z.series tag (fun i => ↥(B a i))).Ext Γ (j a))
    (hc : ∀ l, 0 < c l) (he : 0 ≤ ε)
    (e : μ → E →+* ℂ_[v.resPrime]) (A : List μ) (R : μ → List (Entry β E)) :
    let L := (positions d A R).map (requestAt Z e B tag c ε j)
    0 ≤ sequential L Γ (fun _ => id) ∧
    sequential L Γ (fun _ => id) ≤
      Asymptotic.const Z.U (A.map fun a => capacity d tag ε (R a)).sum := by
  let rate := fun z : μ × Entry β E × Fin d => scalarCost tag ε z.2.1
  let H := fun z : μ × Entry β E × Fin d => windowAt Z tag c ε z.2
  let x := fun (z : μ × Entry β E × Fin d) i (w : P i) =>
    readRaw Z (e z.1) (B z.1) z.2 i (j z.1 i w)
  have fee : ∀ z, (H z).defect (Probe.tap 0) = Asymptotic.const Z.U (rate z) :=
    fun z => window_price Z (tag z.2.1.leaf) (hc _) z.2.1.pos z.2.1.order he z.2.1.floor
  obtain ⟨_,_,_,_,_,_,_,_,nn,up⟩ := attach_priced (T := Z.series) (X := Z.R)
    (P := P) (Q := P) (I := fun z : μ × Entry β E × Fin d => tag z.2.1.leaf)
    H x rate fee (positions d A R) Γ (fun _ => id)
    (fun z => observed_floor (Z := Z) (A := B z.1) (tag := tag) (ex z.1) (e z.1) z.2)
  have cost : ((positions d A R).map rate).sum =
      (A.map fun a => capacity d tag ε (R a)).sum := sum_fee d A R tag ε
  rw [cost] at up
  exact ⟨nn,up⟩

/-- One common extension. Later tests need not be supplied when the
extension is constructed. All old and new entries are still readable. -/
theorem load_all (ex : ∀ a, (letters Z.series tag (fun i => ↥(B a i))).Ext Γ (j a))
    (hc : ∀ l, 0 < c l) (he : 0 ≤ ε)
    (old : ∀ a, Loaded Z (e a) (B a) tag c ε (R₀ a) Γ (j a))
    (R : μ → List (Entry β E)) (A : List μ) (ha : ∀ a, a ∈ A) :
    let L := (positions d A R).map (requestAt Z e B tag c ε j)
    let paid := sequential L Γ (fun _ => id)
    ∃ (W : Z.ι → Type) (_ : ∀ i, Fintype (W i)) (_ : ∀ i, Nonempty (W i))
      (Ξ : Ctx Z.series W) (g : ∀ i, W i → P i),
      Γ.Ext Ξ g ∧
      (∀ a, Loaded Z (e a) (B a) tag c ε (R₀ a ++ R a) Ξ (fun i => j a i ∘ g i)) ∧
      Ξ.price - Γ.price - (A.map fun a => deductions Z d tag c ε (R a)).sum = paid ∧
      0 ≤ paid ∧ paid ≤ Asymptotic.const Z.U (A.map fun a => capacity d tag ε (R a)).sum ∧
      Follow Γ (fun _ => id) L Ξ g := by
  intro L paid
  obtain ⟨W,fw,nw,Ξ,g,ext,sup,net,post⟩ := adjoin L Γ (fun _ => id)
  have bounds := ceiling (j := j) ex hc he e A R
  have seed : seedBill L = (A.map fun a => deductions Z d tag c ε (R a)).sum :=
    sum_seed A R e B tag c ε j
  rw [seed] at net
  refine ⟨W,fw,nw,Ξ,g,ext,?_,net,bounds.1,bounds.2,post⟩
  intro a r hr k
  rcases List.mem_append.mp hr with h|h
  · exact (old a r h k).ext ext
  · exact sup (requestAt Z e B tag c ε j (a,r,k))
      (List.mem_map.mpr ⟨_,covers (ha a) h k,rfl⟩)

end
end Erdos366.LoadGate
