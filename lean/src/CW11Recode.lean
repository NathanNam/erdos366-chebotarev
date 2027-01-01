import CW11Lift

namespace Erdos366.DigitLifts

/- Adapted from digit711/CL11Recode.lean, 1–41, 48–48, 81–104. -/
noncomputable section
open Erdos366.DigitPrice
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

variable {E : Type} [Field E] [NumberField E] (p : Multiplier E)

variable {b : ℕ} (L : Set (Fin b → 𝓞 E))

def affineDigit (x : ↥L × (Fin b → Residue p)) : Fin b → 𝓞 E :=
  fun j => p.value * x.1.val j + boundedDigit p (x.2 j)

theorem affine_class (x : ↥L × (Fin b → Residue p)) (j : Fin b) :
    reduce p (affineDigit p L x j) = x.2 j := by
  have kill : reduce p p.value = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  rw [affineDigit,map_add,map_mul,kill,zero_mul,zero_add,digit_class]

theorem affine_one : Function.Injective (affineDigit p L) := by
  intro x y eq
  have hd : x.2 = y.2 := by
    funext j
    rw [← affine_class p L x j,← affine_class p L y j,eq]
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) hd
  apply mul_left_cancel₀ p.ne
  have e := congrFun eq j
  simp only [affineDigit,hd] at e
  exact add_right_cancel e

def affineEquiv : (↥L × (Fin b → Residue p)) ≃ ↥(Set.range (affineDigit p L)) :=
  Equiv.ofInjective _ (affine_one p L)

end

/- Adapted from digit711/CL11Alphabet.lean, 1–46, 59–66. -/
noncomputable section
open Erdos366.DigitPrice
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
variable {E : Type} [Field E] [NumberField E] {β κ : Type} [Fintype β] [Fintype κ]
    {G : ℕ} {tag : β → Sector}
    {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}

/-- Both alphabets are on one specified base. Each new alphabet is the
whole image, and the letter map evaluates the displayed affine formula. -/
def Enlarged (p : β → Multiplier E) (a : κ) (old : LeafData E G tag Γ)
    (new : LeafData E G tag (Γ.prod (zeroDigits T κ (batch G) tag (fun l => Residue (p l))))) :=
  new.M = old.M ∧
  (∀ l, new.L l = Set.range (affineDigit (p l) (old.L l))) ∧
  ∀ i w l j, (new.f i w l).val j =
    (p l).value * (old.f i w.1 l).val j + boundedDigit (p l) (w.2 a l j)

end

end Erdos366.DigitLifts
