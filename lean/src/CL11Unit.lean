import CL11Recode
import CL11Digits
namespace Erdos366.DigitPrice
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

variable {E : Type} [Field E] [NumberField E] {β : Type}

/-- At a leaf with multiplier one there is a single choice, the
encoded coordinate is unchanged, and this leaf adds zero price. -/
theorem absent_leaf (p : Multiplier E) (hp : p.value = 1) (b : ℕ)
    (L : Set (Fin b → 𝓞 E)) :
    (∀ x, affine p L x = x.1.val) ∧ Fintype.card (Residue p) = 1 ∧
      log (Fintype.card (Residue p)) = 0 := by
  have hu : IsUnit p.value := by rw [hp]; exact isUnit_one
  have f : ∀ x : Residue p, x = 0 := by
    intro x
    rw [← reduce_rep p x,unit_digit p hu x,map_zero]
  have k : Fintype.card (Residue p) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨0,f⟩
  refine ⟨fun x => ?_,k,by simp [k]⟩
  funext i
  rw [affine,hp,one_mul,unit_digit p hu,add_zero]

/-- Report the charge per packet in units of batch size times
the root mass. The digit height remains an explicit parameter. -/
theorem normalized_digits (κ : Type) [Fintype κ] [Nonempty κ] [Fintype β]
    {b : ℕ} (hb : 0 < b) (tag : β → Sector) (R : β → Type)
    [∀ l, Fintype (R l)] (h : ℝ) {ω : ℝ} (hw : 0 < ω) :
    digitAmount κ b tag R h / ((Fintype.card κ : ℝ) * b * ω) =
      h * ∑ l, ((tag l).mass / ω) * log (Fintype.card (R l)) := by
  have hc : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold digitAmount
  rw [Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

end
end Erdos366.DigitPrice
