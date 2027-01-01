import SK1546Separate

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

theorem envelope1546 {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {B : Test E A} {b : Erdos366.TwoCuts.Family X} {e : ℝ}
    {v : FinPlace E} (Z : ScaledModel v 0) (hc : extends1503 B b e)
    (M P V : Test E A) (F : Read Z.series (fun _ => A)) {m p f : ℝ}
    (hM : (M.read Z).UB F (Asymptotic.const Z.U m))
    (hP : (P.read Z).UB (V.read Z) (Asymptotic.const Z.U p))
    (hF : F.UB ⊥ (Asymptotic.const Z.U f))
    (hV : let Γ := Erdos366.TwoCuts.actual Z A b
          Γ.eval (F ⊔ V.read Z) (fun _ => id) = Γ.eval F (fun _ => id)) :
    Z.testPrice.cost (B + (M + P + V)) ≤ Z.testPrice.cost B + (m + p + f + e) := by
  let Γ := Erdos366.TwoCuts.actual Z A b
  have hx : Γ.Assigns (fun _ => A) (fun _ => id) :=
    (Ctx.assigns_base Z.series (fun _ => A)).ext (Ctx.more_ext _ _)
  have joins : ((M + P + V).read Z).UB (F ⊔ V.read Z)
      (Asymptotic.const Z.U m + Asymptotic.const Z.U p) := by
    rw [Test.read_add,Test.read_add]
    have r := (hM.sup hP).sup_right (V.read Z)
    rwa [sup_assoc F,sup_idem] at r
  have free : Γ.eval F (fun _ => id) ≤ Asymptotic.const Z.U f :=
    (hF hx).trans_eq ((congrArg (· + Asymptotic.const Z.U f) (Ctx.eval_bot hx)).trans (zero_add _))
  have val := (joins hx).trans (add_le_add (hV.trans_le free) le_rfl)
  have fee := (abs_le.mp (transferRead1537 Z hc (M+P+V))).1
  rw [sub_add_eq_add_sub,le_sub_iff_add_le,add_comm,← sub_eq_add_neg,sub_le_iff_le_add] at fee
  have raw := fee.trans (add_le_add (add_le_add val le_rfl) le_rfl)
  apply (Asymptotic.const_le (u := Z.U)).mp
  rw [Z.const_testPrice,map_add,Z.const_testPrice]
  simpa only [map_add,add_comm,add_left_comm,add_assoc] using raw

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.envelope1546
