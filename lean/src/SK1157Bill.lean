import SK1157Total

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


open Finset WindowPrice Real
set_option maxHeartbeats 4400000
set_option maxRecDepth 45000

variable {K : Type} [Field K] [NumberField K] (p : PairData181) (κ : ℝ)


/-- The full charge, minus denominator credit, plus only the positive
    shortfall in transferring the computed differences place by place. -/
def bill1157 (V : Finset (FinPlace K)) (C : ℝ) (W D : FinPlace K → ℝ)
    (c : ℝ) (q : FinPlace K → ℝ) (u : ℝ) :=
  u - (∑ v ∈ V, v.place.weight * D v) +
    ∑ v ∈ V, v.place.weight * max 0 (C - W v + D v - (c - q v))

theorem optimal1157 (C W D c q z : ℝ) :
    max 0 (C-W+D-(c-q)) ≤ max 0 (C+z-c) + max 0 (q-(W-D+z)) ∧
    max 0 (C-W+D-(c-q)) = max 0 (C+(c-C)-c) + max 0 (q-(W-D+(c-C))) := by
  constructor
  · exact max_le (add_nonneg (le_max_left ..) (le_max_left ..))
      (by linarith only [le_max_right 0 (C+z-c),le_max_right 0 (q-(W-D+z))])
  · rw [show C+(c-C)-c = 0 by ring,max_self,zero_add]
    congr 1
    ring

def fits1157 (V : Finset (FinPlace K)) (C : ℝ) (W D : FinPlace K → ℝ) (β : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (c : ℝ) (q : FinPlace K → ℝ) (u : ℝ),
    mixture1157 p κ c q u ∧ bill1157 V C W D c q u ≤ β + η

variable {V : Finset (FinPlace K)} {C β : ℝ} {W D : FinPlace K → ℝ}

theorem covers1157 (hk : 0 < κ) (h : fits1157 p κ V C W D β) :
    (∑ v ∈ V, v.place.weight * (C - W v)) ≤ β := by
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨c,q,u,hm,hb⟩ := h η hη
  refine le_trans ?_ hb
  unfold bill1157
  refine le_trans ?_ (add_le_add (sub_le_sub (sumCharge1157 p κ hk hm V) le_rfl) le_rfl)
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [le_max_right 0 (C-W v+D v-(c-q v))]) v.place.weight_pos.le

theorem separate1157 (h : limitCost1157 p κ V C W D β) : fits1157 p κ V C W D β := by
  intro ε he
  let R := ∑ v ∈ V, v.place.weight
  have hn : 0 ≤ R := sum_nonneg fun v _ => v.place.weight_pos.le
  let η := ε/(1+2*R)
  have hp : 0 < 1+2*R := by positivity
  have hη : 0 < η := div_pos he hp
  have heq : η * (1+2*R) = ε := div_mul_cancel₀ ε hp.ne'
  obtain ⟨c,q,u,z,hc,ha,hb,hu⟩ := h η hη
  refine ⟨c,q,u,hc,?_⟩
  unfold bill1157
  have hm : (∑ v ∈ V, v.place.weight * max 0 (C-W v+D v-(c-q v))) ≤ R * (2*η) := by
    unfold R
    rw [sum_mul]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
      (max_le (by positivity) (by linarith only [ha,hb v hv])) v.place.weight_pos.le
  linarith only [hm,heq,hu]

variable (a : Plan d G) (sys : WindowPrice.System E)

def oneBill1157 : Prop :=
  let r := first d a
  ∀ B : Test E r.env, B.Taps →
  ∀ (J : Type) [Fintype J] (W : J → Win E r.env) (I : J → Band) (H V : J → ℝ),
    (∀ j, (W j).tau = 0) →
    (∀ (j : J) (φ : E →+* ℂ) (x : r.Ω),
      ‖φ (((W j).x x : E) / ((W j).d : E))‖ ≤ Real.exp (V j)) →
    let T := B + r.markers + ∑ j, Test.win (W j) (I j) (H j)
    let T' := B + r.markers + ∑ j, Test.win (W j) (I j)
      (H j + max (a.κ₀ * V j / (I j).lo) (a.κ₀ * V j / (I j).hi))
    ∀ F : Finset (FinPlace E), T.Covered F →
      fits1157 p a.κ₀ F (sys.C.cost T) (fun v => (sys.W v a.κ₀).cost T)
        (dues1157 a.κ₀ W I) (sys.C.cost T' - sys.C.cost T +
        (normalizer r * archFee d a +
          ∑ j, a.κ₀ * (W j).cut.I.mass * Real.log 5 / (I j).lo))

theorem fromBill1157 (h : oneBill1157 d p a sys) : groupedAt175 d a sys := by
  intro B hB J iJ W I H V hw he T T' F hF
  exact covers1157 p a.κ₀ a.pos (h B hB J W I H V hw he F hF)

theorem fromTotal1157 (h : totalCost1157 d p a sys) : oneBill1157 d p a sys := by
  intro B hB J iJ W I H V hw he T T' F hF
  exact separate1157 p a.κ₀ (h B hB J W I H V hw he F hF)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bill1157
#print axioms Erdos366.Skeleton.Neutral.optimal1157
#print axioms Erdos366.Skeleton.Neutral.fits1157
#print axioms Erdos366.Skeleton.Neutral.covers1157
#print axioms Erdos366.Skeleton.Neutral.separate1157
#print axioms Erdos366.Skeleton.Neutral.oneBill1157
#print axioms Erdos366.Skeleton.Neutral.fromBill1157
#print axioms Erdos366.Skeleton.Neutral.fromTotal1157
