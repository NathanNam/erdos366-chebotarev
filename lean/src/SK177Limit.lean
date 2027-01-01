import SK177Places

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open WindowPrice
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (sys : WindowPrice.System E)

/-- Test construction for one plan and prefix, in raw cost units. The
error may be arbitrarily small after fixing the entire place set. -/
def tiles177 : Prop :=
  let r := first d a
  let Q := b.pr ∪ large d a
  let F := fibres177 E Q
  ∀ ε : ℝ, 0 < ε →
  ∃ (B : Test E r.env) (J : Type) (inst : Fintype J) (W : J → Win E r.env)
    (I : J → Band) (H V : J → ℝ) (D : Finset (FinPlace E)),
    letI := inst
    let T := B + r.markers + ∑ j, Test.win (W j) (I j) (H j)
    let T' := B + r.markers + ∑ j, Test.win (W j) (I j)
      (H j + max (a.κ₀ * V j / (I j).lo) (a.κ₀ * V j / (I j).hi))
    B.Taps ∧ (∀ j, (W j).tau = 0) ∧
    (∀ j (φ : E →+* ℂ) (x : r.Ω),
      ‖φ (((W j).x x : E) / ((W j).d : E))‖ ≤ Real.exp (V j)) ∧
    Disjoint F D ∧ T.Covered (F ∪ D) ∧
    sys.C.cost (plain d b t U a l) - sys.C.cost T ≤ ε ∧
    sys.C.cost T' ≤ sys.C.cost (lower d b t U a l) + ε ∧
    (∑ j, a.κ₀ * (W j).cut.I.mass * Real.log 5 / (I j).lo) ≤ ε ∧
    (∀ p ∈ Q, ∀ v : PPlace E p.val, (sys.W v.val a.κ₀).cost T ≤
      (sys.W v.val a.κ₀).cost (changed d b t U a l p v)) ∧
    (∑ v ∈ D, v.place.weight * ((sys.W v a.κ₀).cost T - sys.C.cost T)) ≤ ε

/-- Keep the actual total and background normalization of the consumer. -/
theorem totalRaw177 :
    normalizer (first d a) * total d b t U a l sys =
    ∑ p ∈ b.pr ∪ large d a, ∑ v : PPlace E p.val,
      v.place.weight * (sys.C.cost (plain d b t U a l) -
        (sys.W v.val a.κ₀).cost (changed d b t U a l p v)) := by
  unfold total
  simp only [Finset.mul_sum, saving, net177]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ?_
  have hn := norm177 d a
  field_simp

theorem allowanceRaw177 :
    normalizer (first d a) * allowance d b t U a l sys =
    sys.C.cost (lower d b t U a l) - sys.C.cost (plain d b t U a l) +
      normalizer (first d a) * archFee d a := by
  unfold allowance Calibration.net
  have hn := norm177 d a
  field_simp
  ring

theorem complete177 (hg : groupedAt175 d a sys) (ht : tiles177 d b t U a l sys) :
    total d b t U a l sys ≤ allowance d b t U a l sys := by
  let Q := b.pr ∪ large d a
  let F := fibres177 E Q
  let m := ∑ p ∈ Q, ∑ v : PPlace E p.val, v.place.weight
  have hm : 0 ≤ m := Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg fun v _ => v.place.weight_pos.le
  refine le_of_mul_le_mul_left ?_ (norm177 d a)
  rw [allowanceRaw177]
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := η / (m+4)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨B,J,inst,W,I,H,V,D,hB,hτ,hV,hd,hc,hδ,hc',hfee,hw,hex⟩ := ht ε he
  let r := first d a
  let T := B + r.markers + ∑ j, Test.win (W j) (I j) (H j)
  let loss := fun v : FinPlace E => v.place.weight * (sys.C.cost T - (sys.W v a.κ₀).cost T)
  have hp := hg B hB J W I H V hτ hV (F ∪ D) hc
  rw [Finset.sum_union hd] at hp
  have hD : -(∑ v ∈ D, loss v) ≤ ε := by
    rw [← Finset.sum_neg_distrib]
    simp only [loss, ← mul_neg, neg_sub]
    exact hex
  have hs : normalizer r * total d b t U a l sys ≤ (∑ v ∈ F, loss v) + m * ε := by
    unfold F m
    rw [totalRaw177,sumFibres177,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    unfold loss
    change _ ≤ v.place.weight * _ + v.place.weight * ε
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    linarith only [hδ,hw p hp v]
  have hη' : (m+4) * ε = η := mul_div_cancel₀ _ (by positivity : m+4 ≠ 0)
  unfold loss T r at hs hD
  linarith only [hp,hs,hD,hδ,hc',hfee,hη']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tiles177
#print axioms Erdos366.Skeleton.Neutral.totalRaw177
#print axioms Erdos366.Skeleton.Neutral.allowanceRaw177
#print axioms Erdos366.Skeleton.Neutral.complete177
