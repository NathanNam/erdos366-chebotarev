import SK1775End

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


open Erdos366.FixedTaps WindowPrice
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice Erdos366.Nested
open Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
open Erdos366.TwoCuts
set_option maxHeartbeats 840000
set_option maxRecDepth 12000
variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : Env X} {I U J K : Sector} {H S₀ Y₀ : ℝ} {x : X → Vec ι}
omit [IsGalois ℚ E]

theorem codePair1776 (E : Type) [Field E] [NumberField E] (tx : A.Typed I x)
    {g : Erdos366.CascadeGate.Plan} (hp : Erdos366.CascadeGate.Ready g I J Y₀ S₀ H) :
    coded1775 (E:=E) (A:=env g A J ι)
      (fun _ _ Z s => stageRead Z.series g A J x H s)
      (2 * toll (Fintype.card ι) H S₀) := by
  let B := arena A g.mid g.drop₁ (Box ι g.r)
  have loc : (env g A J ι).Local B Prod.fst := Env.local_fst
  have ty := (y_type A g.mid g.drop₁ ι g.r).post liftBox
  have d₁ := vertical1775 E ((diff_type hp.1 (tx.post (reduce g.r))).comp loc) g.d₁
  have z₁ := tilted1775 E ((z_type A g.mid g.drop₁ ι g.r).comp loc)
    (site_bound ι hp.2.2.1)
  have v₁ := vertical1775 E ((Carry.typed x hp.1.left_le (old_type x tx g.r)
    (y_type A g.mid g.drop₁ ι g.r)).comp loc) H
  have d₂ := vertical1775 E (diff_type hp.2.1 (ty.post (reduce g.q))) g.d₂
  have z₂ := tilted1775 E (z_type B J g.drop₂ ι g.q) (site_bound ι hp.2.2.2)
  have v₂ := vertical1775 E (Carry.typed keep hp.2.1.left_le (old_type keep ty g.q)
    (y_type B J g.drop₂ ι g.q)) H
  have both := sum1775 (sum1775 (sum1775 d₁ z₁) v₁) (sum1775 (sum1775 d₂ z₂) v₂)
  simp only [zero_add, add_zero] at both
  rw [two_mul (toll (Fintype.card ι) H S₀)]
  exact both

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.codePair1776
