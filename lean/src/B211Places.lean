import A212Clear
import C211Tail

namespace Erdos366.Prices.Other
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}

def infinity (K : Type) [Field K] [NumberField K] : Finset (Place K) :=
  Finset.univ.image Place.inf

@[simp] theorem inf_mem (v : InfinitePlace K) : Place.inf v ∈ infinity K :=
  Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

@[simp] theorem fin_not_mem (v : FinPlace K) : Place.fin v ∉ infinity K := by
  simp [infinity]

theorem split_inf {w : Place K} (hw : w ∈ infinity K) :
    ∃ v, w = Place.inf v := by
  obtain ⟨v,_,h⟩ := Finset.mem_image.mp hw
  exact ⟨v,h.symm⟩

theorem disjoint_finite (T : Finset (FinPlace K)) :
    Disjoint (infinity K) (T.image Place.fin) := by
  apply Finset.disjoint_left.mpr
  intro w hw hf
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hf
  exact fin_not_mem v hw

/-- Any target set can be enlarged before approximation to include
every place above a prime factor of the common denominator. -/
theorem enlarge (T : Finset (FinPlace K)) (ha : 0 < a) :
    ∃ U : Finset (FinPlace K), T ⊆ U ∧ ∀ w : FinPlace K, w.resPrime.val ∣ a → w ∈ U := by
  have hz : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hf := Filter.eventually_cofinite.mp
    (Place.eventually_iff_fin.mp (Place.eventually_one (x := (a : K)) hz))
  refine ⟨T ∪ hf.toFinset,Finset.subset_union_left,fun w hw => ?_⟩
  apply Finset.mem_union_right
  rw [Set.Finite.mem_toFinset]
  change w.abv (a : K) ≠ 1
  exact (lt_of_le_of_lt (multiple_bound w hw) (by norm_num)).ne

/-- This bound is uniform over all finite places, independently of
the set of primes at which the comparison will eventually be tested. -/
theorem finite_rate (K : Type) [Field K] [NumberField K] (ha : 0 < a) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ (w : FinPlace K) (n : ℕ),
      (w.abv (a : K))⁻¹ ^ n ≤ Real.exp (n * F) := by
  obtain ⟨U,_,hu⟩ := enlarge (∅ : Finset (FinPlace K)) ha
  let f := fun w : FinPlace K => |Real.log (w.abv (a : K))|
  have hp : 0 ≤ ∑ w ∈ U, f w := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨_,hp,fun w n => ?_⟩
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (inv_nonneg.mpr (w.abv.nonneg _))
  by_cases hw : w.resPrime.val ∣ a
  · have hpos : 0 < w.abv (a : K) := (map_pos_of_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne'))
    rw [← Real.log_le_iff_le_exp (inv_pos.mpr hpos), Real.log_inv]
    exact (neg_le_abs _).trans (Finset.single_le_sum (f := f) (fun _ _ => abs_nonneg _) (hu w hw))
  · rw [unit_of_avoids w hw,inv_one]
    exact Real.one_le_exp hp


end
end Erdos366.Prices.Other
