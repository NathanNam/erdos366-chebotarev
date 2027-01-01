import CH77Joint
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

variable [Fintype μ]

/-- The exact charge for a register on a single independent packet. -/
def alone (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime])
    (B : β → Set (Fin d → 𝓞 E)) [∀ i, Fintype ↥(B i)] [∀ i, Nonempty ↥(B i)]
    (tag : β → Sector) (c : β → ℝ) (ε : ℝ) (R : List (Entry β E)) :=
  sequential (requests Z ι B tag c ε R) (letters Z.series tag (fun i => ↥(B i)))
    (fun _ => id)

/-- Add markers to each fresh packet separately and take the product.
The resulting charge is the sum of the separate charges, including when
a list is empty. Every coordinate map is retained for subsequent use. -/
theorem independent_base (Z : ScaledModel v κ) (e : μ → E →+* ℂ_[v.resPrime])
    (B : μ → β → Set (Fin d → 𝓞 E))
    [∀ a i, Fintype ↥(B a i)] [∀ a i, Nonempty ↥(B a i)]
    (tag : β → Sector) (hc : ∀ l, 0 < c l) (he : 0 ≤ ε) (R₀ : μ → List (Entry β E)) :
    let bills := fun a => alone Z (e a) (B a) tag c ε (R₀ a)
    ∃ (P : Z.ι → Type) (_ : ∀ i, Fintype (P i)) (_ : ∀ i, Nonempty (P i))
      (Γ : Ctx Z.series P) (j : ∀ a i, P i → ∀ l, ↥(B a l)),
      (∀ a, (letters Z.series tag (fun i => ↥(B a i))).Ext Γ (j a)) ∧
      (∀ a, Loaded Z (e a) (B a) tag c ε (R₀ a) Γ (j a)) ∧
      Γ.price - (∑ a, (letters Z.series tag (fun i => ↥(B a i))).price) -
        (∑ a, deductions Z d tag c ε (R₀ a)) = ∑ a, bills a ∧
      ∀ a, 0 ≤ bills a ∧ bills a ≤ Asymptotic.const Z.U (capacity d tag ε (R₀ a)) := by
  intro bills
  let base := fun a => letters Z.series tag (fun i => ↥(B a i))
  have empty : ∀ a, Loaded Z (e a) (B a) tag c ε [] (base a) (fun _ => id) := by
    intro a r hr
    simp at hr
  choose D fd nd Δ g ex obs net nn up using fun a =>
    make_register (Z := Z) (A := B a) (Γ := base a) (j := fun _ => id)
      (tag := tag) (base a).ext_refl hc he (empty a) (R₀ a)
  let _ : ∀ a i, Fintype (D a i) := fd
  let _ : ∀ a i, Nonempty (D a i) := nd
  let Γ := Ctx.pi (C := D) Δ
  have proj := Erdos366.DigitMotion.pi_ext (C := D) Δ
  refine ⟨fun i => ∀ a, D a i,fun _ => inferInstance,fun _ => inferInstance,Γ,
    fun a i x => g a i (x a),fun a => (ex a).trans (proj a),?_,?_,fun a => ⟨nn a,up a⟩⟩
  · intro a r hr k
    exact (obs a r (by simpa only [List.nil_append] using hr) k).ext (proj a)
  · unfold Γ
    rw [Ctx.price_pi,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun a _ => net a)

end
end Erdos366.LoadGate
