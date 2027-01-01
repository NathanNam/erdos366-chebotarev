import SK1157Sample
import SK175Law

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

/-- One common nonnegative linear combination for all places, allowing
    normalization of finite dilation products and finite averages. -/
def mixture1157 (c : ℝ) (q : FinPlace K → ℝ) (u : ℝ) : Prop :=
  ∃ (m : ℕ) (w a : Fin (m+1) → ℝ) (f : Fin (m+1) → FinPlace K → ℝ) (b : Fin (m+1) → ℝ),
    (∀ i, 0 < w i) ∧ (∀ i, sample1157 p κ (a i) (f i) (b i)) ∧
    c = (∑ i, w i * a i) ∧ q = (fun v => ∑ i, w i * f i v) ∧ u = ∑ i, w i * b i

theorem sumCharge1157 (hk : 0 < κ) {c u : ℝ} {q : FinPlace K → ℝ}
    (h : mixture1157 p κ c q u) (V : Finset (FinPlace K)) :
    (∑ v ∈ V, v.place.weight * (c - q v)) ≤ u := by
  obtain ⟨m,w,a,f,b,hw,hh,rfl,rfl,rfl⟩ := h
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (charge1157 p κ hk V (hh i)) (hw i).le))
  simp only [← sum_sub_distrib,← mul_sub,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => mul_left_comm _ _ _

/-- The finite-place correction from clearing each auxiliary denominator. -/
def dues1157 {X J : Type} {A : Env X} [Fintype J]
    (W : J → Win K A) (I : J → Band) (v : FinPlace K) :=
  ∑ j, (W j).cut.I.mass / (I j).lo * (κ * -log (v.abv (W j).d))

/-- A common baseline z for the frozen price and every sampled price.
    The last inequality is the entire bill, with the denominator credit. -/
def limitCost1157 (V : Finset (FinPlace K)) (C : ℝ) (W D : FinPlace K → ℝ)
    (budget : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (c : ℝ) (q : FinPlace K → ℝ) (u z : ℝ),
    mixture1157 p κ c q u ∧
    C + z ≤ c + η ∧
    (∀ v ∈ V, q v ≤ W v - D v + z + η) ∧
    u - (∑ v ∈ V, v.place.weight * D v) ≤ budget + η

theorem paid1157 (hk : 0 < κ) {V : Finset (FinPlace K)}
    {C β : ℝ} {W D : FinPlace K → ℝ}
    (h : limitCost1157 p κ V C W D β) :
    (∑ v ∈ V, v.place.weight * (C - W v)) ≤ β := by
  let R := ∑ v ∈ V, v.place.weight
  have hn : 0 ≤ R := sum_nonneg fun v _ => v.place.weight_pos.le
  apply le_of_forall_pos_le_add
  intro ε he
  let η := ε/(1+2*R)
  have hp : 0 < 1+2*R := by positivity
  have heq : η * (1+2*R) = ε := div_mul_cancel₀ ε hp.ne'
  obtain ⟨c,q,u,z,hc,ha,hb,hu⟩ := h η (div_pos he hp)
  have ht := sumCharge1157 p κ hk hc V
  have hh : (∑ v ∈ V, v.place.weight * (C - W v)) ≤
      (∑ v ∈ V, v.place.weight * (c-q v)) -
      (∑ v ∈ V, v.place.weight * D v) + R*(2*η) := by
    unfold R
    rw [sum_mul,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    rw [← mul_sub,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha,hb v hv]) v.place.weight_pos.le
  exact hh.trans (by linarith only [heq,hu,ht])

variable (a : Plan d G) (sys : WindowPrice.System E)

/-- Precisely the current trial route, with no exemption for old markers,
    nonpositive bounds, auxiliary tests or nonempty prime sets. -/
def totalCost1157 : Prop :=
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
      limitCost1157 p a.κ₀ F (sys.C.cost T) (fun v => (sys.W v a.κ₀).cost T)
        (dues1157 a.κ₀ W I) (sys.C.cost T' - sys.C.cost T +
        (normalizer r * archFee d a +
          ∑ j, a.κ₀ * (W j).cut.I.mass * Real.log 5 / (I j).lo))

theorem grouped1157 (h : totalCost1157 d p a sys) : groupedAt175 d a sys := by
  intro B hB J iJ W I H V hw he T T' F hF
  exact paid1157 p a.κ₀ a.pos (h B hB J W I H V hw he F hF)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mixture1157
#print axioms Erdos366.Skeleton.Neutral.sumCharge1157
#print axioms Erdos366.Skeleton.Neutral.dues1157
#print axioms Erdos366.Skeleton.Neutral.limitCost1157
#print axioms Erdos366.Skeleton.Neutral.paid1157
#print axioms Erdos366.Skeleton.Neutral.totalCost1157
#print axioms Erdos366.Skeleton.Neutral.grouped1157
