import SK1557Data
import SK1544End
import SK212Gamma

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
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 5200000
set_option maxRecDepth 18500

omit [IsGalois ℚ E]

def loss1571 : ℝ := (finrank ℚ E:ℝ) * (Count d:ℝ) +
    3 * (Fintype.card (Fin (Count d) × (E →+* ℂ)) : ℝ)

theorem localUpper1571 (M : Rows d) (s : Alphabet d → ℝ)
    (hN : (Count d:ℝ) ≤ exp ((G:ℝ)^4))
    (hM : boundedEntries M (exp ((G:ℝ)^4))) (hs : ∀ c, |s c| ≤ exp ((G:ℝ)^4))
    (i : Fin (Count d)) (σ : E →+* ℂ) :
    localDepth1557 M s i σ ≤ 3*(G:ℝ)^4 := by
  unfold localDepth1557
  rw [← logResidual]
  let a := arr186 M s σ.toRatAlgHom
  let V := Submodule.span ℂ {z | ∃ j, j < i ∧ z = a j}
  let r := Metric.infDist (a i) (V : Set (EuclideanSpace ℂ (Alphabet d)))
  change log r ≤ _
  have h : r ≤ ‖a i‖ := (Metric.infDist_le_dist_of_mem
    (x:=a i) (s:=(V : Set (EuclideanSpace ℂ (Alphabet d)))) V.zero_mem).trans_eq (dist_zero_right _)
  rcases (Metric.infDist_nonneg : 0 ≤ r).eq_or_lt with hr | hr
  · rw [show r = 0 from hr.symm,log_zero]
    positivity
  have ub : r ≤ exp ((G:ℝ)^4)^3 :=
    h.trans (readings186 M s (one_le_exp (by positivity)) hN hM hs σ.toRatAlgHom i)
  exact (log_le_log hr ub).trans_eq (by rw [log_pow,log_exp]; norm_num)

theorem localLower1571 (M : Rows d) (s : Alphabet d → ℝ)
    (hN : (Count d:ℝ) ≤ exp ((G:ℝ)^4))
    (hM : boundedEntries M (exp ((G:ℝ)^4))) (hm : Function.Bijective M.mulVec)
    (hs : ∀ c, |s c| ≤ exp ((G:ℝ)^4))
    (hp : ∀ c, 0 < s c) (hl : ∀ c, -(G:ℝ)^4 ≤ log (s c))
    (i : Fin (Count d)) (σ : E →+* ℂ) :
    -(loss1571 d * (G:ℝ)^4) ≤ localDepth1557 M s i σ := by
  let f : Fin (Count d) × (E →+* ℂ) → ℝ := fun j => localDepth1557 M s j.1 j.2
  have total : (∑ j, f j) = (finrank ℚ E:ℝ) * ∑ c, log (s c) := by
    rw [Fintype.sum_prod_type]
    simp only [f,totalLocal1557]
    exact gamma212 M hm s hp
  have low : (Count d:ℝ) * (-(G:ℝ)^4) ≤ ∑ c, log (s c) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Count] using
      (Finset.sum_le_sum (s:=Finset.univ) fun j _ => hl j)
  have per (j : Fin (Count d) × (E →+* ℂ)) (_ : j ∈ Finset.univ) :
      0 ≤ 3*(G:ℝ)^4 - f j :=
    sub_nonneg.mpr (localUpper1571 d M s hN hM hs j.1 j.2)
  have point := Finset.single_le_sum per (Finset.mem_univ (i,σ))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,total] at point
  change -(loss1571 d * (G:ℝ)^4) ≤ f (i,σ)
  unfold loss1571
  linarith only [point, mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) (finrank ℚ E)),
    show 0 ≤ (G:ℝ)^4 by positivity]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.loss1571
#print axioms Erdos366.Skeleton.Neutral.localUpper1571
#print axioms Erdos366.Skeleton.Neutral.localLower1571
