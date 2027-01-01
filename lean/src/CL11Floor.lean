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

variable {E : Type} [Field E] [NumberField E] {α : Type} {u : Ultrafilter α}
    {κ β : Type} {b : ℕ} (p : β → Multiplier E) (L : κ → β → Set (Fin b → 𝓞 E))

/-- One reindexing for the complete table. -/
def packed :
    ((∀ a l, ↥(L a l)) × Box κ b (fun l => Residue (p l))) ≃
      (∀ a l, ↥(Set.range (affine (p l) (L a l)))) where
  toFun w a l := recode (p l) (L a l) (w.1 a l,w.2 a l)
  invFun w := (fun a l => ((recode (p l) (L a l)).symm (w a l)).1,
    fun a l => ((recode (p l) (L a l)).symm (w a l)).2)
  left_inv w := by simp
  right_inv w := by simp

theorem floor_iso [Fintype κ] [Fintype β] [∀ a l, Fintype ↥(L a l)]
    [∀ a l, Nonempty ↥(L a l)] (T : Series u) (tag : β → Sector) :
    let U := fun a l => ↥(Set.range (affine (p l) (L a l)))
    let _f : ∀ a l, Fintype (U a l) := fun a l => Fintype.ofEquiv _ (recode (p l) (L a l))
    let _n : ∀ a l, Nonempty (U a l) := fun a l =>
      Nonempty.map (recode (p l) (L a l)) inferInstance
    let old := Ctx.base T (X := fun _ => ∀ a l, ↥(L a l))
      (fun _ => Env.pi fun a => background (fun l => ↥(L a l)) tag)
    let new := Ctx.base T (X := fun _ => ∀ a l, U a l)
      (fun _ => Env.pi fun a => background (U a) tag)
    new.Iso (old.prod (zeroDigits T κ b tag (fun l => Residue (p l))))
      (fun _ => packed p L) := by
  intro U f n old new
  refine ⟨.of_forall fun _ => ?_,.of_forall fun i => ?_⟩
  · intro J x y
    constructor
    · intro h a l e
      exact congrArg (recode (p l) (L a l)) (Prod.ext (h.1 a l e) (h.2 a l e))
    · intro h
      have he (a : κ) (l : β) (z : tag l ≤ J) :
          (x.1 a l,x.2 a l) = (y.1 a l,y.2 a l) :=
        (recode (p l) (L a l)).injective (h a l z)
      exact ⟨fun a l z => congrArg Prod.fst (he a l z),fun a l z => congrArg Prod.snd (he a l z)⟩
  · simp only [old,new,zeroDigits,Ctx.base_b,Ctx.prod_b,Body.comap_tap,Function.id_comp]
    rw [← Body.tap_pair]
    exact le_antisymm (Body.tap_mono _ _ fun _ _ e => (packed p L).injective e)
      (Body.tap_mono _ _ fun _ _ e => congrArg (packed p L) e)

end
end Erdos366.DigitPrice
