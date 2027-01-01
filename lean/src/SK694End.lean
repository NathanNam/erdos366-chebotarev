import SK406End
import E57SupportScore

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


open MvPolynomial Erdos366.Edge Finset
variable {R I L : Type} [CommRing R] [Field L]
    (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v) (f : R →+* L)
    {b : ℝ} (hb : 0 < b) (w : I → ℝ) (z : I → L)
    (hz : ∀ i, v (z i) = Real.exp (-(w i / b)))
set_option maxHeartbeats 3200000

include hz in
theorem monomial694 (m : I →₀ ℕ) :
    v (m.prod fun j k => z j ^ k) = Real.exp (-(weight w m / b)) := by
  rw [Erdos366.Edge.weight,Finsupp.sum,Finsupp.prod,Finset.sum_div,← Finset.sum_neg_distrib,
    Real.exp_sum,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow,hz,← Real.exp_nat_mul]
  congr 1
  ring

include hv in
theorem sum694 {J : Type} (s : Finset J) (a : J → L) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (a i) ≤ c) : v (∑ i ∈ s, a i) ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv _ _).trans (max_le (h i (mem_insert_self i s))
      (ih (fun j hj => h j (mem_insert_of_mem hj))))

include hv hz hb in
theorem polynomial694 (p : MvPolynomial I R) {a δ : ℝ} (hp : Above w a p)
    (hf : ∀ m ∈ p.support, v (f (p.coeff m)) ≤ Real.exp (δ/b)) :
    v (eval₂ f z p) ≤ Real.exp (-((a-δ)/b)) := by
  rw [p.as_sum,eval₂_sum]
  refine sum694 v hv _ _ (Real.exp_pos _).le ?_
  intro m hm
  rw [eval₂_monomial,map_mul,monomial694 v w z hz]
  refine (mul_le_mul_of_nonneg_right (hf m hm) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have h := div_le_div_of_nonneg_right (hp m hm) hb.le
  rw [sub_div]
  linarith

include hv hz hb in
theorem shift694 (p : MvPolynomial I R) {a δ d : ℝ} (hp : Above w a p)
    (hf : ∀ m ∈ p.support, v (f (p.coeff m)) ≤ Real.exp (δ/b))
    (t : L) (ht : v t ≤ Real.exp (d/b)) :
    v (t * eval₂ f z p) ≤ Real.exp (-((a-(d+δ))/b)) := by
  rw [map_mul]
  refine (mul_le_mul ht (polynomial694 v hv f hb w z hz p hp hf) (v.nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

open Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (p : FinPlace K)

theorem coeff694 (q : MvPolynomial I K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in Z.U, ∀ m ∈ q.support,
      (S.lab (Z.cold p j)).av ((S.arena.emb.comp ι) (q.coeff m)) ≤ Real.exp (δ / (Z.b j : ℝ)) := by
  filter_upwards [eventually_all.mpr (fun m : ↥q.support =>
    scalar406 Z p (ι (q.coeff m)) hδ)] with j hj
  exact fun m hm => (hj ⟨m,hm⟩).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.monomial694
#print axioms Erdos366.Skeleton.Neutral.sum694
#print axioms Erdos366.Skeleton.Neutral.polynomial694
#print axioms Erdos366.Skeleton.Neutral.shift694
#print axioms Erdos366.Skeleton.Neutral.coeff694
