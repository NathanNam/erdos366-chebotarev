import CN11Final
namespace Erdos366.LinearGate
noncomputable section
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open Erdos366.MixedGate
open Erdos366.RemovalGate



open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β] [Fintype K]
    {G : ℕ} {tag : β → Sector} {m : β → Multiplier E}
    {v₀ : FinPlace E} {ξ : ℝ} {L : ScaledModel v₀ ξ} 
    {P Q : L.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}

theorem vector_affine {O : Type} [CommRing O] {b : ℕ} (d a : O)
    (M : Matrix (Fin b) (Fin b) O) (x y : Fin b → O) :
    vector b d (M.mulVec (a • x + y)) =
    base b d a * vector b d (M.mulVec x) + vector b d (M.mulVec y) := by
  rw [Matrix.mulVec_add,Matrix.mulVec_smul]
  unfold Erdos366.RingGate.vector
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,add_mul,mul_assoc]

/-- The integral table is exactly the coefficient map for the matrix output. -/
theorem signal_value {A : L.ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {Λ : Ctx L.series A} (d : LeafData E G tag Λ)
    (hb : 0 < batch G) (δ : 𝓞 E) (l : β) (i : L.ι) (w : A i) :
    signals (table hb δ (frame E)) d l i w =
      vector (batch G) δ ((d.M l).mulVec (d.f i w l).val) := by
  change vector (batch G) δ (fun k => frame E (fun j =>
     (frame E).symm ((d.M l).mulVec (d.f i w l).val k) j)) = _
  simp only [AddEquiv.apply_symm_apply]

theorem signal_stocks {A : L.ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {Λ : Ctx L.series A} (d : LeafData E G tag Λ)
    {j : ∀ i, Q i → A i} (e : Λ.Ext Δ j)
    (hb : 0 < batch G) (δ : 𝓞 E) (lab : labels tag t) :
    Stocks Δ (fun n i => signals (table hb δ (frame E)) d n i ∘ j i) t := by
  induction t with
  | leaf B n =>
    obtain rfl := (show B = tag n from lab)
    obtain ⟨ty,fx⟩ := letter d e n
    let f := fun a : ↥(d.L n) => vector (batch G) δ ((d.M n).mulVec a.val)
    have eq : (fun i => signals (table hb δ (frame E)) d n i ∘ j i) =
        fun i b => f (d.f i (j i b) n) := by
      funext i b
      exact signal_value d hb δ n i _
    change Floor Δ (tag n) (fun i => signals (table hb δ (frame E)) d n i ∘ j i)
    rw [eq]
    exact ⟨ty.mono fun _ hi _ _ p => congrArg f (hi p),fx.map fun _ => f⟩
  | node _ _ _ _ il ik => exact ⟨il lab.1,ik lab.2⟩


end
end Erdos366.LinearGate
