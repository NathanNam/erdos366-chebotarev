import CE76Final
import AV76List
namespace Erdos366.DualGate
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
open Erdos366.Literal

/-- Each target is finite or admits integral coordinates of finite rank. -/
def Admits (A : Type) [AddCommGroup A] : Prop :=
  Finite A ∨ ∃ (ι : Type) (_ : Finite ι), Nonempty (A ≃+ Vec ι)

variable {A Y : Type} [AddCommGroup A]

/-- The map is additive on all inputs. It only needs to separate the
values on this particular table, which may combine different contexts. -/
structure Code (v : Y → A) where
  B : Type
  [grp : AddCommGroup B]
  [fin : Finite B]
  e : A →+ B
  sep : ∀ y z, e (v y) = e (v z) → v y = v z

attribute [instance] Code.grp Code.fin

theorem code_exists [Finite Y] (ok : Admits A) (v : Y → A) : Nonempty (Code v) := by
  rcases ok with hf | ⟨ι,hι,⟨c⟩⟩
  · exact ⟨⟨A,AddMonoidHom.id A,fun _ _ h => h⟩⟩
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite ι
  let r := Finset.univ.sup (fun z : Y × ι => (c (v z.1) z.2).natAbs)
  have fit : Fits (c ∘ v) r := by
    intro y i
    exact Finset.le_sup (f := fun z : Y × ι => (c (v z.1) z.2).natAbs)
      (Finset.mem_univ (y,i))
  exact ⟨⟨Digits ι r,(encode ι r).comp c.toAddMonoidHom,
    fun y z h => c.injective (separates fit y z h)⟩⟩

end
end Erdos366.DualGate
