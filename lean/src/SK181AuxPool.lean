import SK181AuxGrid
import SK181AuxPage
import SK181AuxReduce
import CV11Pool

/- Signed window prices. Adapted from WindowPrice/Candidate.lean and costs711/CV11Pool.lean.
   All calculations use the original tests and laboratories. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
noncomputable section
namespace Erdos366.Skeleton.Neutral
open Erdos366.PacketCosts
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.WindowPrice.Pool
open OAI.NumberTheory.Beal.Mean
open Cone OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)


variable (v₀ : FinPlace K)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {κ : ℝ}
section
variable [pr : Profiles] (t : Test K A)
/-- product formula gap181 for a test, before fee181. -/
def gap181 (s : Finset (FinPlace K)) (hk : 0 < κ) (g : Factor) : ℝ :=
  ∑ v ∈ s, v.place.weight * ((frozen Z v₀ g).testPrice.cost t - (thermal Z v hk g).cost t)
    - ((frozen Z v₀ g).testPrice.cost (t.discount181 κ) - (frozen Z v₀ g).testPrice.cost t)

include pr

lemma gap_bdd181 (s : Finset (FinPlace K)) (hk : 0 < κ) :
    Bdd (gap181 Z v₀ t s hk) :=
  (Bdd.sum s _ (fun v _ =>
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t).sub
      (TestPrice.cost_bdd (thermal_at Z v hk) t)).smul v.place.weight)).sub
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) (t.discount181 κ)).sub
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t))

end

variable {D : Type} [Fintype D] (P : Mux K A Unit D 1)
variable (h : Z.WindowProtocol)
include h

variable {t : Test K A} (m : P.Match181 t)
include m

/-! ## Costs of the packed protocol

On each sheet we use a new unit of measurement given by that sheet's
scale factor.
-/

variable [DecidableEq D] (g : Factor) (n : ℕ)

lemma cold_grid181 :
    (P.grid g n).cost (Z.coldLab v₀) 0 =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost t := by
  refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [stretch _ _ _ h, m.cost₀]

lemma warm_grid181 (v : FinPlace K) (hk : 0 < κ) :
    Z.mean v κ (fun z => (P.grid g n).cost (Z.thermalLab hk z) 0) =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (thermal Z v hk (P.factor g s)).cost t := by
  have eq (z : Z.Z v κ) :
      (P.grid g n).cost (Z.thermalLab hk z) 0 =
        ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
          (scaledWarm Z v hk (P.factor g s) z).testPrice.cost t := by
    refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [stretch_v _ _ h, m.cost₀]
  simp only [eq, Mean.sum, Mean.mul]
  rfl

variable [pr : Profiles]
include pr

lemma discount_grid181 (hk : 0 < κ) :
    (P.grid g n).cost (Z.coldLab v₀) ((P.grid g n).discount181 κ) ≤
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost (t.discount181 κ) := by
  refine (P.cost_grid g _ (P.discount181 κ) n).trans_le (Finset.sum_le_sum fun s _ => ?_)
  rw [stretch _ _ _ h]
  exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor g s).property.le


variable [Costs] [UnivBose] [Degree.PenaltyTheory] (hs : S.Valid) (hf : SensorFormula)
include hs hf
/-- Weighted product formula for the grid's scale template times arbitrary g. -/
lemma gap_grid181 (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    ∑ s : Mux.WindowProtocol D n, (P.factor g s).val * gap181 Z v₀ t V hk (P.factor g s) ≤
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * (κ * P.gridFee181 n) := by
  have ineq := (Z.signed181 (P.grid g n) hf hs v₀ (V := V) (fun i => m.win _ hc i.1) hk).trans
    (add_le_add (sub_le_sub (discount_grid181 Z v₀ P h m g n hk) le_rfl) le_rfl)
  simp only [cold_grid181 _ _ _ h m, warm_grid181 _ _ h m, P.fee_grid181 g n] at ineq
  rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
  refine le_trans (le_of_eq ?_) ineq
  simp only [gap181, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  all_goals rw [Finset.sum_comm]; simp only [mul_left_comm]

omit [DecidableEq D] in
lemma final_gap181
    (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    dilation (gap181 Z v₀ t V hk) ≤ κ * t.fee181 := by
  classical
  refine ge_of_tendsto' ((Mux.Match181.limit_gridFee P m).const_mul κ) fun n => ?_
  exact dilation_le (gap_bdd181 Z v₀ t V hk) (P.ratioProd (n := n)) fun g =>
    gap_grid181 Z v₀ P h m g n hs hf V hc hk


omit m in
theorem literal181 (ht : t.Literal) : (realFrame Z v₀).Pf181 t := by
  obtain ⟨D, _, P, m⟩ := Mux.exists_match181 t ht
  intro κ hk V hc
  rw [← sub_le_iff_le_add']
  have eq := final_gap181 Z v₀ P h m hs hf V hc hk
  unfold gap181 at eq
  simpa only [C_cost, W_cost _ _ _ _ hk, Mean.sub, Mean.sum, Mean.mul] using eq

end Erdos366.Skeleton.Neutral
end

#print axioms Erdos366.Skeleton.Neutral.gap181
#print axioms Erdos366.Skeleton.Neutral.gap_bdd181
#print axioms Erdos366.Skeleton.Neutral.cold_grid181
#print axioms Erdos366.Skeleton.Neutral.warm_grid181
#print axioms Erdos366.Skeleton.Neutral.discount_grid181
#print axioms Erdos366.Skeleton.Neutral.gap_grid181
#print axioms Erdos366.Skeleton.Neutral.final_gap181
#print axioms Erdos366.Skeleton.Neutral.literal181
