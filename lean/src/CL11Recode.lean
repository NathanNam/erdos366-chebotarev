import CK11Final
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

/-- Any nonzero multiplier. In particular one is allowed. -/
structure Multiplier (E : Type) [Field E] [NumberField E] where
  value : 𝓞 E
  ne : value ≠ 0

variable {E : Type} [Field E] [NumberField E] (p : Multiplier E)

abbrev Residue := 𝓞 E ⧸ Ideal.span ({p.value} : Set (𝓞 E))

instance residueFintype : Fintype (Residue p) := by
  have hn : Ideal.span ({p.value} : Set (𝓞 E)) ≠ ⊥ := by
    intro h
    have hm : p.value ∈ Ideal.span ({p.value} : Set (𝓞 E)) := Ideal.subset_span (Set.mem_singleton _)
    rw [h] at hm
    exact p.ne hm
  let f : Finite (Residue p) := Ideal.finiteQuotientOfFreeOfNeBot _ hn
  exact Fintype.ofFinite _

def reduce : 𝓞 E →+* Residue p := Ideal.Quotient.mk _

/-- The zero digit has representative zero, also for the trivial quotient. -/
def representative (x : Residue p) : 𝓞 E :=
  if x = 0 then 0 else (Ideal.Quotient.mk_surjective x).choose

theorem reduce_rep (x : Residue p) : reduce p (representative p x) = x := by
  unfold representative
  split
  · rename_i eq; exact (map_zero _).trans eq.symm
  · exact (Ideal.Quotient.mk_surjective x).choose_spec

theorem unit_digit (hu : IsUnit p.value) (x : Residue p) : representative p x = 0 := by
  have kill : reduce p p.value = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hx : x = 0 := by
    obtain ⟨b,hb⟩ := (hu.dvd : p.value ∣ representative p x)
    exact (reduce_rep p x).symm.trans (by rw [hb,map_mul,kill,zero_mul])
  simp [representative,hx]

variable {b : ℕ} (L : Set (Fin b → 𝓞 E))

def affine (x : ↥L × (Fin b → Residue p)) : Fin b → 𝓞 E :=
  fun j => p.value * x.1.val j + representative p (x.2 j)

theorem affine_residue (x : ↥L × (Fin b → Residue p)) (j : Fin b) :
    reduce p (affine p L x j) = x.2 j := by
  have kill : reduce p p.value = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  rw [affine,map_add,map_mul,kill,zero_mul,zero_add,reduce_rep]

theorem affine_injective : Function.Injective (affine p L) := by
  intro x y eq
  have hd : x.2 = y.2 := by
    funext j
    rw [← affine_residue p L x j,← affine_residue p L y j,eq]
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) hd
  apply mul_left_cancel₀ p.ne
  have e := congrFun eq j
  simp only [affine,hd] at e
  exact add_right_cancel e

def recode : (↥L × (Fin b → Residue p)) ≃ ↥(Set.range (affine p L)) :=
  Equiv.ofInjective _ (affine_injective p L)

end
end Erdos366.DigitPrice
