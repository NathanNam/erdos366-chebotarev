import SK1531End
import SK186Padding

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


open Global366.GainLink.Packet
open scoped BigOperators
open Real

omit [IsGalois ℚ E] in
theorem deduct1544 (M : Rows d) (i : Fin (Count d)) : 0 ≤ deduction d M i := by
  unfold deduction
  refine Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun m _ => ?_
  have hl : 0 < d.mesh.z m.val :=
    d.mesh.positive.trans_le (d.mesh.increasing.monotoneOn (show 0 ≤ d.mesh.N from Nat.zero_le _)
      (show m.val ≤ d.mesh.N from m.isLt.le) (Nat.zero_le _))
  have hr : d.mesh.z m.val ≤ d.mesh.z (m.val+1) :=
    (d.mesh.increasing (show m.val ≤ d.mesh.N from m.isLt.le)
      (show m.val+1 ≤ d.mesh.N from m.isLt) (Nat.lt_succ_self _)).le
  dsimp only
  exact Finset.sum_nonneg fun a _ => ite_nonneg (log_nonneg ((one_le_div hl).mpr hr)) le_rfl

omit [IsGalois ℚ E] in
theorem factors1544 (p₀ : ℕ → ℕ) :
    ∀ᶠ G : ℕ in atTop, (Count d:ℝ) ≤ exp ((G:ℝ)^4) ∧
    ∀ c : Alphabet d, |factors (scaledMass d) (reserveDepth d p₀ G) c| ≤ exp ((G:ℝ)^4) := by
  have grow : Tendsto (fun G : ℕ => (G:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have all : ∀ᶠ G : ℕ in atTop, ∀ i, scaledMass d i ≤ (G:ℝ)^4 :=
    Filter.eventually_all.mpr fun i => grow.eventually (eventually_ge_atTop (scaledMass d i))
  filter_upwards [all,(tendsto_exp_atTop.comp grow).eventually
    (eventually_ge_atTop (Count d:ℝ))] with G hu hb
  refine ⟨hb,?_⟩
  have hd : 0 ≤ reserveDepth d p₀ G := by
    unfold reserveDepth
    exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  rintro (a|a|a)
  · change |exp (scaledMass d a)| ≤ _
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (hu a)
  · change |(1:ℝ)| ≤ _
    rw [abs_one]
    exact one_le_exp (by positivity)
  · change |exp (-reserveDepth d p₀ G)| ≤ _
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((neg_nonpos.mpr hd).trans (by positivity))

omit [IsGalois ℚ E] in
theorem gamma1544 (M : Rows d) (i : Fin (Count d)) (s : Alphabet d → ℝ)
    (hN : (Count d:ℝ) ≤ exp ((G:ℝ)^4))
    (hM : boundedEntries M (exp ((G:ℝ)^4))) (hs : ∀ c, |s c| ≤ exp ((G:ℝ)^4)) :
    gamma M s (· < ·) i ≤ (Fintype.card (E →ₐ[ℚ] ℂ) : ℝ) * (3*(G:ℝ)^4) := by
  unfold gamma
  have h₀ : 1 ≤ exp ((G:ℝ)^4) := one_le_exp (by positivity)
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun σ _ => ?_
  let a := arr186 M s σ
  let V := Submodule.span ℂ {z | ∃ j, j < i ∧ z = a j}
  let r := Metric.infDist (a i) (V : Set (EuclideanSpace ℂ (Alphabet d)))
  change log r ≤ _
  have h : r ≤ ‖a i‖ := (Metric.infDist_le_dist_of_mem
    (x:=a i) (s:=(V : Set (EuclideanSpace ℂ (Alphabet d)))) V.zero_mem).trans_eq (dist_zero_right _)
  rcases (Metric.infDist_nonneg : 0 ≤ r).eq_or_lt with hr | hr
  · rw [show r = 0 from hr.symm,log_zero]
    positivity
  have ub : r ≤ exp ((G:ℝ)^4)^3 := h.trans (readings186 M s h₀ hN hM hs σ i)
  exact (log_le_log hr ub).trans_eq (by rw [log_pow,log_exp]; norm_num)

omit [IsGalois ℚ E] in
theorem selected1544 (p₀ : ℕ → ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ M : Rows d, boundedEntries M (exp ((G:ℝ)^4)) →
      ∀ i, selectedWidth187 d p₀ G M i ≤ (Fintype.card (E →ₐ[ℚ] ℂ) : ℝ) * (3*(G:ℝ)^4) := by
  filter_upwards [factors1544 d p₀] with G hg M bound i
  exact (sub_le_self _ (deduct1544 d M i)).trans (gamma1544 d M i _ hg.1 bound hg.2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.deduct1544
#print axioms Erdos366.Skeleton.Neutral.factors1544
#print axioms Erdos366.Skeleton.Neutral.gamma1544
#print axioms Erdos366.Skeleton.Neutral.selected1544
