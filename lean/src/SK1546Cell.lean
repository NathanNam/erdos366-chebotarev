import SK1546Warm

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.QuotientTerm Erdos366.MixedGate Erdos366.TapPrice
open Erdos366.RawPacket Erdos366.RemovalGate
open WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open scoped BigOperators NumberField
set_option maxHeartbeats 5400000
set_option maxRecDepth 17500

omit [IsGalois ℚ E]

open Erdos366.RingGate Erdos366.PacketFamily Erdos366.ShadowField Erdos366.SourceCost
open Erdos366.MarkerFee Erdos366.ShadowGate
variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)
    {v : FinPlace E} (Z : ScaledModel v 0)

theorem cellWarm1546 (ord : Ordered I t) (lab : labels tag t)
    (h : ℝ) (hh : 0 ≤ h) (top : h ≤ marker G) :
    let Γ := Erdos366.TwoCuts.actual Z b.B b.body
    let leaf := fun y : b.Y => fun l => (b.leaf.f (b.back y) l).val
    let Δ := Γ.more (fun i => Body.tap (Z.series.lab i) (up h) leaf)
    Δ.At (X := fun _ => Extension (batch G) δ) (fun _ => up h) (fun _ => b.out) := by
  intro Γ leaf Δ
  let f := Erdos366.ShadowProduct.table (batch_positive G) δ (frame E)
  obtain ⟨F,fr,ff,φ,sep⟩ := separate1546 f b.out
  have old : Γ.Assigns (fun _ => b.B) (fun _ => id) :=
    (Ctx.assigns_base Z.series (fun _ => b.B)).ext (Ctx.more_ext _ _)
  have ex : Γ.Ext Δ (fun _ => id) := Γ.more_ext _
  have sh := keep_shadow (((side_of_formed b.valid).2.2 Z).2 ()) ex
  have hot : Δ.At (X := fun _ => L → Fin (batch G) → 𝓞 E)
      (fun _ => up h) (fun _ => leaf) :=
    Ctx.at_body (.of_forall fun _ => holds_tap.left _)
  let z := fun l => f ∘ leaf_map b.leaf l ∘ b.back
  have zeq (l : L) (y : b.Y) :
      z l y = vector (batch G) δ ((b.leaf.M l).mulVec (leaf y l)) :=
    Erdos366.ImageGate.matrix_read (δ := δ) (M := b.leaf.M)
      (batch_positive G) (b.leaf.f (b.back y)) l
  have ht (l : L) : b.B.Typed (tag l) (z l) := by
    intro p q r
    have hl : leaf p l = leaf q l := funext fun k => (piece1505 b).ht l k r
    rw [zeq,zeq,hl]
  refine warm1546 (z := fun l (_ : Z.ι) => z l) (Z.tendsto_b.comp Z.tendsto_fst)
    ord lab hh top sh φ (fun _ => sep) ?_ ?_ ?_
  · exact fun l => .of_forall fun _ => ht l
  · exact fun l => (old.ext ex).2.map (fun _ => z l)
  · intro l
    refine hot.of_factors (.of_forall fun _ p q e => ?_)
    rw [zeq,zeq,show leaf p = leaf q from e]

theorem evalWarm1546 (ord : Ordered I t) (lab : labels tag t)
    (h : ℝ) (hh : 0 ≤ h) (top : h ≤ marker G) :
    let Γ := Erdos366.TwoCuts.actual Z b.B b.body
    let leaf := fun y : b.Y => fun l => (b.leaf.f (b.back y) l).val
    let out := fun y : b.Y => fun k => coeff1501 δ k (b.out y)
    let F : Read Z.series (fun _ => b.B) := Read.tap (up h) (fun _ => leaf)
    let V : Read Z.series (fun _ => b.B) := Read.tap (up h) (fun _ => out)
    Γ.eval (F ⊔ V) (fun _ => id) = Γ.eval F (fun _ => id) := by
  intro Γ leaf out F V
  let Δ := Γ.more (fun i => Body.tap (Z.series.lab i) (up h) leaf)
  have assign : Γ.Assigns (fun _ => b.B) (fun _ => id) :=
    (Ctx.assigns_base Z.series (fun _ => b.B)).ext (Ctx.more_ext _ _)
  have assign' : Δ.Assigns (fun _ => b.B) (fun _ => id) := assign.ext (Γ.more_ext _)
  have hv : Δ.At (X := fun _ => Fin (batch G) → 𝓞 E) (fun _ => up h) (fun _ => out) :=
    (cellWarm1546 b Z ord lab h hh top).map (fun _ y k => coeff1501 δ k y)
  have ev : Γ.eval (F ⊔ V) (fun _ => id) =
      Γ.eval F (fun _ => id) + Δ.eval V (fun _ => id) := by
    have key := (Internal.Read.realizes_tap (up h) (fun _ => leaf)).eval_sup assign V
    simp only [Body.comap_id] at key
    exact key
  have save := Internal.Read.realizes_tap (up h) (fun _ => out) assign'
  simp only [Body.comap_id] at save
  have zero := Ctx.Free.price hv
  rw [zero, sub_self] at save
  exact ev.trans ((congrArg (_ + ·) save).trans (add_zero _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cellWarm1546
#print axioms Erdos366.Skeleton.Neutral.evalWarm1546
