import SK211HBase
import H68Floor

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


open OAI.NumberTheory.Beal.Profile Erdos366.Rho Erdos366.Sep Erdos366.Raise
open MeasureTheory

/-- The high window, before the floor is raised. -/
theorem highProfile211 (D : Band) {a c H : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : D.hi * a + c ≤ H) :
    Admissible D H (D.lid 0 a c) ∧
      lowered (a-0) (D.lid 0 a c) = D.lid 0 0 c ∧
      (∀ᵐ t ∂logHaar, t * D.lid 0 0 c t ≤ c) := by
  refine ⟨⟨D.window_lid ..,Eventually.of_forall fun _ ht => D.lid_of_notMem _ _ _ ht,
    Eventually.of_forall fun t ht => ?_⟩,?_,Eventually.of_forall fun t => ?_⟩
  · have ht₀ := D.mem_pos ht
    rw [D.lid_of_mem _ _ _ ht,max_eq_right (by positivity : 0 ≤ a + c / t),mul_add,
      mul_div_cancel₀ _ ht₀.ne']
    exact (add_le_add (mul_le_mul_of_nonneg_right ht.2.le ha) (le_refl c)).trans he
  · funext t
    unfold lowered
    rw [sub_zero]
    by_cases ht : t ∈ D
    · have ht₀ := D.mem_pos ht
      rw [D.lid_of_mem _ _ _ ht,D.lid_of_mem _ _ _ ht,
        max_eq_right (by positivity : 0 ≤ a + c / t),add_sub_cancel_left,zero_add]
    · rw [D.lid_of_notMem _ _ _ ht,D.lid_of_notMem _ _ _ ht,
        max_eq_left (sub_nonpos.mpr ha)]
  · by_cases ht : t ∈ D
    · have ht₀ := D.mem_pos ht
      rw [D.lid_of_mem _ _ _ ht,zero_add,max_eq_right (div_nonneg hc ht₀.le),
        mul_div_cancel₀ _ ht₀.ne']
    · rwa [D.lid_of_notMem _ _ _ ht,mul_zero]

/-- Half-open low cell. -/
theorem lowProfile211 {u w z H : ℝ} (hu : 0 < u) (hz : 0 ≤ z) (he : w*z ≤ H) :
    Admissible (Set.Ico u w) H (rise 0 z (Set.Ico u w)) := by
  refine ⟨(isBand_Ico hu w).window_rise _ _,Eventually.of_forall fun _ ht =>
    rise_of_notMem _ _ ht,Eventually.of_forall fun t ht => ?_⟩
  rw [rise_of_mem _ _ ht,max_eq_right hz]
  exact (mul_le_mul_of_nonneg_right ht.2.le hz).trans he

/-- The rescaled high lid is supported on the low half-open cell
and stays below its constant height even at the energy endpoint. -/
theorem fitProfile211 (D : Band) {p z u w c H : ℝ}
    (hp : 0 < p) (hz : 0 ≤ z) (hu : 0 < u)
    (hl : u ≤ D.lo/p) (hh : D.hi/p ≤ w) (hc : c ≤ z * D.lo) (he : w*z ≤ H) :
    Admissible (Set.Ico u w) H (fun t => D.lid 0 0 c (p*t)) ∧
      (fun t => D.lid 0 0 c (p*t)) ≤ rise 0 z (Set.Ico u w) := by
  have mem (t : ℝ) (ht : p*t ∈ D) : t ∈ Set.Ico u w :=
    ⟨hl.trans ((div_le_iff₀' hp).mpr ht.1),((lt_div_iff₀' hp).mpr ht.2).trans_le hh⟩
  have bound (t : ℝ) : D.lid 0 0 c (p*t) ≤ z := by
    by_cases ht : p*t ∈ D
    · rw [D.lid_of_mem _ _ _ ht,zero_add]
      exact max_le hz ((div_le_iff₀ (D.mem_pos ht)).mpr
        (hc.trans (mul_le_mul_of_nonneg_left ht.1 hz)))
    · rwa [D.lid_of_notMem _ _ _ ht]
  refine ⟨⟨(D.window_lid 0 0 c).dilate hp,Eventually.of_forall fun t ht =>
    D.lid_of_notMem _ _ _ (mt (mem t) ht),Eventually.of_forall fun t ht =>
      (mul_le_mul_of_nonneg_left (bound t) (hu.le.trans ht.1)).trans
        ((mul_le_mul_of_nonneg_right ht.2.le hz).trans he)⟩,?_⟩
  intro t
  by_cases ht : t ∈ Set.Ico u w
  · rw [rise_of_mem _ _ ht,max_eq_right hz]
    exact bound t
  · rw [rise_of_notMem _ _ ht]
    exact (D.lid_of_notMem _ _ _ (mt (mem t) ht)).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.highProfile211
#print axioms Erdos366.Skeleton.Neutral.lowProfile211
#print axioms Erdos366.Skeleton.Neutral.fitProfile211
