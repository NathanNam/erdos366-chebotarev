import SK1158Trial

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

/-- Retain old trials with their own thresholds, alongside charged trials. -/

def available1158 (c : ℝ) (q : FinPlace K → ℝ) (u : ℝ) :=
  sample1157 p κ c q u ∨ charged1158 p κ c q u

theorem chargedOrOriginal1158 (hk : 0 < κ) (V : Finset (FinPlace K))
    {c u : ℝ} {q : FinPlace K → ℝ} (h : available1158 p κ c q u) :
    (∑ v ∈ V, v.place.weight * (c - q v)) ≤ u :=
  h.elim (charge1157 p κ hk V) (charge1158 p κ hk V)

def mixture1158 (c : ℝ) (q : FinPlace K → ℝ) (u : ℝ) : Prop :=
  ∃ (m : ℕ) (w a : Fin (m+1) → ℝ) (f : Fin (m+1) → FinPlace K → ℝ) (b : Fin (m+1) → ℝ),
    (∀ i, 0 < w i) ∧ (∀ i, available1158 p κ (a i) (f i) (b i)) ∧
    c = (∑ i, w i * a i) ∧ q = (fun v => ∑ i, w i * f i v) ∧ u = ∑ i, w i * b i

theorem sumCharge1158 (hk : 0 < κ) {c u : ℝ} {q : FinPlace K → ℝ}
    (h : mixture1158 p κ c q u) (V : Finset (FinPlace K)) :
    (∑ v ∈ V, v.place.weight * (c - q v)) ≤ u := by
  obtain ⟨m,w,a,f,b,hw,hh,rfl,rfl,rfl⟩ := h
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (chargedOrOriginal1158 p κ hk V (hh i)) (hw i).le))
  simp only [← sum_sub_distrib,← mul_sub,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => mul_left_comm _ _ _

def fits1158 (V : Finset (FinPlace K)) (C : ℝ) (W D : FinPlace K → ℝ) (β : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (c : ℝ) (q : FinPlace K → ℝ) (u : ℝ),
    mixture1158 p κ c q u ∧ bill1157 V C W D c q u ≤ β + η

variable {V : Finset (FinPlace K)} {C β : ℝ} {W D : FinPlace K → ℝ}

theorem covers1158 (hk : 0 < κ) (h : fits1158 p κ V C W D β) :
    (∑ v ∈ V, v.place.weight * (C - W v)) ≤ β := by
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨c,q,u,hm,hb⟩ := h η hη
  refine le_trans ?_ hb
  unfold bill1157
  refine le_trans ?_ (add_le_add (sub_le_sub (sumCharge1158 p κ hk hm V) le_rfl) le_rfl)
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [le_max_right 0 (C-W v+D v-(c-q v))]) v.place.weight_pos.le

variable (a : Plan d G) (sys : WindowPrice.System E)

def oneBill1158 : Prop :=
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
      fits1158 p a.κ₀ F (sys.C.cost T) (fun v => (sys.W v a.κ₀).cost T)
        (dues1157 a.κ₀ W I) (sys.C.cost T' - sys.C.cost T +
        (normalizer r * archFee d a +
          ∑ j, a.κ₀ * (W j).cut.I.mass * Real.log 5 / (I j).lo))

theorem fromBill1158 (h : oneBill1158 d p a sys) : groupedAt175 d a sys := by
  intro B hB J iJ W I H V hw he T T' F hF
  exact covers1158 p a.κ₀ a.pos (h B hB J W I H V hw he F hF)


theorem preserves1158 (h : oneBill1157 d p a sys) : oneBill1158 d p a sys := by
  intro B hB J iJ W I H V hw he T T' F hF η hη
  obtain ⟨c,q,u,⟨k,w,r,f,b,hw',hr,ha,hq,hu⟩,hb⟩ := h B hB J W I H V hw he F hF η hη
  exact ⟨c,q,u,⟨k,w,r,f,b,hw',fun i => Or.inl (hr i),ha,hq,hu⟩,hb⟩

theorem selectedBill1158 (q : ∀ G, Plan d G) (hg : geometry d q)
    (p₀ : PairData181) (sys : WindowPrice.System E)
    (h : ∀ᶠ G in atTop, currentSeparated d (q G) → oneBill1158 d p₀ (q G) sys) :
    ∀ᶠ G in atTop, groupedAt175 d (q G) sys := by
  filter_upwards [separated d q hg,h] with G hs hh
  exact fromBill1158 d p₀ _ sys (hh hs)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.available1158
#print axioms Erdos366.Skeleton.Neutral.chargedOrOriginal1158
#print axioms Erdos366.Skeleton.Neutral.mixture1158
#print axioms Erdos366.Skeleton.Neutral.sumCharge1158
#print axioms Erdos366.Skeleton.Neutral.fits1158
#print axioms Erdos366.Skeleton.Neutral.covers1158
#print axioms Erdos366.Skeleton.Neutral.oneBill1158
#print axioms Erdos366.Skeleton.Neutral.fromBill1158
#print axioms Erdos366.Skeleton.Neutral.preserves1158
#print axioms Erdos366.Skeleton.Neutral.selectedBill1158
