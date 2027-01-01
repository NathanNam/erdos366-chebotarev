import CT11Product
namespace Erdos366.PacketFamily
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.DigitPrice Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {β K X : Type}
    [Fintype β] [Fintype K] {G : ℕ} {tag : β → Sector} {A : Env X}
    {v : FinPlace E} {κ : ℝ}

/-- The digit environment is fixed before the place and the model. -/
abbrev digits (K : Type) [Fintype K] (G : ℕ) (tag : β → Sector) (m : β → Multiplier E) :=
  fieldOf K (batch G) tag (fun l => Residue (m l))

variable [Fintype X] [Nonempty X]

/-- Use the product presentation needed by Expanded, keeping the
letter maps definitionally equal to those on the single base. -/
def with_digits (m : β → Multiplier E)
    (d : Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m)))
    (L : ScaledModel v κ) :
    LeafData E G tag ((Ctx.base L.series (fun _ => A)).prod
      (zeroDigits L.series K (batch G) tag (fun l => Residue (m l)))) where
  M := d.M
  L := d.L
  fin := d.fin
  ne := d.ne
  a := d.a
  hm := d.hm
  ha := d.ha
  hl := d.hl
  f := fun _ => d.f
  loc := .of_forall fun _ => d.loc
  zero := by
    change AtZero ((Ctx.base L.series (fun _ => A)).prod
      (Ctx.base L.series (fun _ => digits K G tag m))) (fun _ => d.f)
    rw [base_prod L A (digits K G tag m)]
    exact (d.data L).zero

/-- Choose the image alphabet, the bound and its recoding once,
including the exact displayed representative on every input. -/
theorem fixed_change (m : β → Multiplier E) (a : K)
    (d : Erdos366.TwoCuts.Leaves E G tag A) :
    ∃ d' : Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m)),
    ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ),
      Expanded m a (d.data L) (with_digits m d' L) := by
  let F := fun l => Set.range (affine (m l) (d.L l))
  let e := fun l => recode (m l) (d.L l)
  let fo := d.fin
  let no := d.ne
  let fl : ∀ l, Fintype ↥(F l) := fun l => Fintype.ofEquiv _ (e l)
  let nl : ∀ l, Nonempty ↥(F l) := fun l => Nonempty.map (e l) inferInstance
  choose h ha hl using fun l => alphabet_bound (F l)
  let f := fun (w : X × Erdos366.DigitPrice.Box K (batch G) (fun l => Residue (m l))) l =>
    e l (d.f w.1 l,w.2 a l)
  have loc : (A.prod (digits K G tag m)).Local
      (Erdos366.RawPacket.background (fun l => ↥(F l)) tag) f := by
    intro J w z rel l hj
    exact congrArg (e l) (Prod.ext (d.loc rel.1 l hj) (rel.2 a l hj))
  refine ⟨⟨d.M,F,h,d.hm,ha,hl,f,loc⟩,?_⟩
  intro v κ L
  exact ⟨rfl,fun _ => rfl,fun _ _ _ _ => rfl⟩

end
end Erdos366.PacketFamily
