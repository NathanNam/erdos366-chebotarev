import SK196System
import OAI.NumberTheory.Beal.Gauss.BatchArch

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

variable {K A B ν X : Type} [Field K] [Field A] [Field B]
  (T : Gauss.Trial K ν X) (W : X → T.gears.idx → MvPolynomial (Option ν) K)

/-- The entire array on the original layout, without a designated unit
on the deformed side. It need not split over the trial's output legs. -/
abbrev deform197 : Fam (MvPolynomial (Option ν) K) X :=
  ⟨T.gears.idx, T.gears.lay, W⟩

variable [Finite X] (R : Rows X) (r : ℝ) {n : ℕ} (s : Finset (Fin n → X))

/-- Restore all listening labels and restrict the tensor power to s. -/
abbrev tape197 :=
  ((Fam.view _ (T.listen R r)).tmul (deform197 T W)).batch s

theorem tapeOne197 (he : ∀ x, atOne (W x) = T.gears.coeff x) :
    atOne (tape197 T W R r s).total = (T.batchTape R r s).total := by
  let φ : MvPolynomial (Option ν) K →+* MvPolynomial ν K :=
    (Polynomial.evalRingHom 1).comp (MvPolynomial.optionEquivLeft K ν).toRingHom
  have hv (x : X) (j : (T.listen R r).Space) :
      φ ((Fam.view _ (T.listen R r)).coeff x j) =
        (Fam.view _ (T.listen R r)).coeff x j := by
    dsimp only [Fam.view, Fam.basis]
    split
    · exact map_one φ
    · exact map_zero φ
  funext j
  change φ ((tape197 T W R r s).total j) = (T.batchTape R r s).total j
  erw [Fam.total_apply, Fam.total_apply, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  change φ (∏ i, (Fam.view (MvPolynomial (Option ν) K) (T.listen R r)).coeff (u.val i) (j i).1 *
      W (u.val i) (j i).2) =
    ∏ i, (Fam.view (MvPolynomial ν K) (T.listen R r)).coeff (u.val i) (j i).1 *
      T.gears.coeff (u.val i) (j i).2
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hw (x : X) (k : T.gears.idx) : φ (W x k) = T.gears.coeff x k :=
    congrFun (he x) k
  rw [map_mul, hv, hw]

/-- Only the original tensor must have integral coefficients. -/
theorem tapeInt197 : ∀ i d, IsIntegral ℤ (((T.batchTape R r s).total i).coeff d) :=
  fun i d => Gauss.intPoly_coeff (T.batchTape_int R r s i) d

theorem tapeNe197 (he : ∀ x, atOne (W x) = T.gears.coeff x) (hs : s.Nonempty) :
    (tape197 T W R r s).total ≠ 0 := by
  apply atOne_ne
  rw [tapeOne197 T W R r s he]
  exact T.batchTape_ne R r hs

variable [Finite ν]

theorem tapeEval197 (he : ∀ x, atOne (W x) = T.gears.coeff x) (hs : s.Nonempty)
    {a : Arena K B} {p : PriceAt B} (hg : Good a p) (w : Option ν → ℝ) :
    a.eval w ∘ (tape197 T W R r s).total ≠ 0 :=
  Gauss.eval_ne (hg.inj w) (tapeNe197 T W R r s he hs)

/-- Evaluate in the selected arena after any extension of constants. -/
theorem tapeMapEval197 (he : ∀ x, atOne (W x) = T.gears.coeff x) (hs : s.Nonempty)
    {a : Arena A B} {p : PriceAt B} (hg : Good a p) (e : K →+* A) (w : Option ν → ℝ) :
    a.eval w ∘ MvPolynomial.map e ∘ (tape197 T W R r s).total ≠ 0 := by
  apply Gauss.eval_ne (hg.inj w)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (tapeNe197 T W R r s he hs)
  exact Function.ne_iff.mpr ⟨k,
    (map_ne_zero_iff _ (MvPolynomial.map_injective e e.injective)).mpr hk⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.deform197
#print axioms Erdos366.Skeleton.Neutral.tape197
#print axioms Erdos366.Skeleton.Neutral.tapeOne197
#print axioms Erdos366.Skeleton.Neutral.tapeInt197
#print axioms Erdos366.Skeleton.Neutral.tapeNe197
#print axioms Erdos366.Skeleton.Neutral.tapeEval197
#print axioms Erdos366.Skeleton.Neutral.tapeMapEval197
