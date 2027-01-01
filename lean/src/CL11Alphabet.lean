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
variable {E : Type} [Field E] [NumberField E] {β κ : Type} [Fintype β] [Fintype κ]
    {G : ℕ} {tag : β → Sector}
    {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}

/-- Only finiteness is used for the pointwise embedding bound here.
Uniform moderate growth for a sequence of inputs is a separate issue. -/
theorem alphabet_bound {b : ℕ} (L : Set (Fin b → 𝓞 E)) [Finite ↥L] :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (x : ↥L) j (σ : E →+* ℂ), ‖σ (x.val j)‖ ≤ exp a := by
  let g := fun x : ↥L × Fin b × (E →+* ℂ) => ‖x.2.2 (x.1.val x.2.1)‖
  obtain ⟨r,hr⟩ := (Set.finite_range g).bddAbove
  refine ⟨max 0 r,le_max_left ..,fun x j σ => ?_⟩
  have le : g (x,j,σ) ≤ r := hr ⟨(x,j,σ),rfl⟩
  exact le.trans
    ((le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

/-- Both alphabets are on one specified base. Each new alphabet is the
whole image, and the letter map evaluates the displayed affine formula. -/
def Expanded (p : β → Multiplier E) (a : κ) (old : LeafData E G tag Γ)
    (new : LeafData E G tag (Γ.prod (zeroDigits T κ (batch G) tag (fun l => Residue (p l))))) :=
  new.M = old.M ∧
  (∀ l, new.L l = Set.range (affine (p l) (old.L l))) ∧
  ∀ i w l j, (new.f i w l).val j =
    (p l).value * (old.f i w.1 l).val j + representative (p l) (w.2 a l j)

theorem make_change (p : β → Multiplier E) (a : κ) (old : LeafData E G tag Γ) :
    ∃ new, Expanded p a old new := by
  let F := zeroDigits T κ (batch G) tag (fun l => Residue (p l))
  let L := fun l => Set.range (affine (p l) (old.L l))
  let e := fun l => recode (p l) (old.L l)
  let fo := old.fin
  let no := old.ne
  let fl : ∀ l, Fintype ↥(L l) := fun l => Fintype.ofEquiv _ (e l)
  let nl : ∀ l, Nonempty ↥(L l) := fun l => Nonempty.map (e l) inferInstance
  choose h ha hl using fun l => alphabet_bound (L l)
  let f := fun i (w : P i × Box κ (batch G) (fun l => Residue (p l))) l =>
    e l (old.f i w.1 l,w.2 a l)
  have loc : (Γ.prod F).Local (fun _ => background (fun l => ↥(L l)) tag) f := by
    filter_upwards [old.loc] with i hi
    intro J x y h l hj
    exact congrArg (e l) (Prod.ext (hi h.1 l hj) (h.2 a l hj))
  have hz := old.zero
  unfold AtZero at hz
  have hf := (Ctx.assigns_base T (X := fun _ => Box κ (batch G) (fun l => Residue (p l)))
    (fun _ => fieldOf κ (batch G) tag (fun l => Residue (p l)))).2
  have zero : AtZero (Γ.prod F) f :=
    ((hz.ext (Γ.prod_ext_left F)).pair (hf.ext (Γ.prod_ext_right F))).map
      (fun _ z l => e l (z.1 l,z.2 a l))
  refine ⟨⟨old.M,L,h,old.hm,ha,hl,f,loc,zero⟩,rfl,fun _ => rfl,?_⟩
  intros
  rfl

end
end Erdos366.DigitPrice
