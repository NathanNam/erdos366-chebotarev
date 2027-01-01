import SK381End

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
set_option maxHeartbeats 4200000

theorem product393 {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a*b) ≤ 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) hb).trans ha

include hv

theorem add393 {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a+b) ≤ 1 :=
  (hv a b).trans (max_le ha hb)

theorem sub393 {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a-b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact add393 v hv ha (by rw [v.map_neg]; exact hb)

theorem poly393 {c x : K} (hc : v c ≤ 1) (hx : v x ≤ 1) (n : ℕ) :
    v (poly335 n c x) ≤ 1 := by
  unfold poly335
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine add393 v hv ih ?_
    rw [map_pow,v.map_neg]
    exact pow_le_one₀ (v.nonneg _) (product393 v hc hx)

theorem adjust393 {D c x a b : K} (hc : v c ≤ 1) (hx : v x ≤ 1)
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hg : v ((1-D)*x) ≤ 1) (n : ℕ) :
    v (adjust335 n D c x a b) ≤ 1 :=
  add393 v hv ha (product393 v (product393 v hg (poly393 v hv hc hx n))
    (sub393 v hv hb (product393 v hc ha)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product393
#print axioms Erdos366.Skeleton.Neutral.add393
#print axioms Erdos366.Skeleton.Neutral.sub393
#print axioms Erdos366.Skeleton.Neutral.poly393
#print axioms Erdos366.Skeleton.Neutral.adjust393
