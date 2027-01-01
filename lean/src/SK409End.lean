import SK407Affine
import SK393Ball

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


open Finset
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
variable {R : ℝ} {c C D p q x : K}
set_option maxHeartbeats 6400000

theorem product409 (a b : K) (ha : v a * R < 1) (hb : v b * R < 1)
    (hx : v x ≤ R) : v (a*b*x)*R < 1 := by
  have hr := (v.nonneg x).trans hx
  rw [map_mul,map_mul]
  calc
    _ ≤ v a * v b * R * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
        (mul_nonneg (v.nonneg a) (v.nonneg b))) hr
    _ = (v a * R)*(v b * R) := by ring
    _ ≤ v a * R := mul_le_of_le_one_right (mul_nonneg (v.nonneg a) hr) hb.le
    _ < 1 := ha

include hv

theorem phase409 (n : ℕ) (hR : 1 ≤ R) (hc : v c ≤ R) (hC : v C ≤ R)
    (hx : v x * R < 1) (hd : v ((1-D)*x)*R < 1) :
    v (couple335 n c x C) ≤ R ∧
    v (unitStep407 n D c x) = 1 ∧
    v (gain407 n D c x) ≤ v (1-D) * v x ∧ v (gain407 n D c x)*R < 1 := by
  have hr := zero_le_one.trans hR
  have hx' : v x ≤ 1 := (le_mul_of_one_le_right (v.nonneg x) hR).trans hx.le
  have hc' : v (c*x) ≤ 1 := by
    rw [map_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hc (v.nonneg x)).trans hx.le
  have hp : v (poly335 n c x) ≤ 1 := by
    unfold poly335
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      refine add393 v hv ih ?_
      rw [map_pow,v.map_neg]
      exact pow_le_one₀ (v.nonneg _) hc'
  have hg : v (gain407 n D c x) ≤ v ((1-D)*x) := by
    rw [gain407,map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) hp
  have hg' := (mul_le_mul_of_nonneg_right hg hr).trans_lt hd
  refine ⟨?_,?_,by simpa only [map_mul] using hg,hg'⟩
  · rw [couple335,map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) hp).trans
      ((hv _ _).trans (max_le (hx'.trans hR) hC))
  · have hu : v (-(c*gain407 n D c x)) < v 1 := by
      rw [v.map_neg,map_mul,mul_comm,map_one]
      exact (mul_le_mul_of_nonneg_left hc (v.nonneg _)).trans_lt hg'
    rw [unitStep407,sub_eq_add_neg,hv.add_eq_left_of_lt (AbsoluteValue.map_neg _) hu,map_one]

theorem pair409 (n : ℕ) (hR : 1 ≤ R) (hc : v c ≤ R) (hC : v C ≤ R)
    (hp : v p * R < 1) (hq : v q * R < 1) (hd : v ((1-D)*p)*R < 1)
    (hx : v x ≤ R) :
    v (couple335 n c (p*q*x) C) ≤ R ∧
    v (unitStep407 n D c (p*q*x)) = 1 ∧
    v (gain407 n D c (p*q*x)) ≤ v (1-D) * v (p*q*x) ∧
    v (gain407 n D c (p*q*x))*R < 1 := by
  apply phase409 v hv n hR hc hC (product409 v p q hp hq hx)
  rw [← mul_assoc,← mul_assoc]
  exact product409 v _ _ hd hq hx

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product409
#print axioms Erdos366.Skeleton.Neutral.phase409
#print axioms Erdos366.Skeleton.Neutral.pair409
