import P13Base

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}
variable [CharZero A] {F : Type} [Field F] [NumberField F] {j : F →+* A}
variable {v : FinPlace ℚ}

/-- The weight n_w will be present in the probability distribution. -/
def damage (i : K →+* A) (T : Test K) (ht : 0 < t) (q : Pair H v) : ℝ :=
  H.real T.sites (i ∘ T.entries) -
    (rescale q ht).price.real T.sites (i ∘ T.entries)

omit [NumberField K] in
theorem damage_nn (i : K →+* A) (T : Test K) (ht : 0 < t) (q : Pair H v) :
    0 ≤ damage i T ht q := by
  have h := dominated q ht T.sites (T := i ∘ T.entries)
    (fun x => (T.integral x).map i.toIntAlgHom)
  rw [H.val_eq_real _ (T.map_ne i), (rescale q ht).price.val_eq_real _ (T.map_ne i)] at h
  exact sub_nonneg.mpr (WithBot.coe_le_coe.mp h)

omit [NumberField K] in
theorem damage_cont (i : K →+* A) (T : Test K) (ht : 0 < t) :
    Continuous (fun q : Pair H v => damage i T ht q) := by
  simp only [damage,rescale_real]
  exact continuous_const.sub
    (continuous_const.mul (continuous_sample_real _ _))

def primeCost (ν : PrimeLaws H) (i : K →+* A) (T : Test K) (ht : 0 < t)
    (v : FinPlace ℚ) : ℝ :=
  ∫ q, damage i T ht q ∂(ν v : Measure (Pair H v))

def placeMass (ν : PrimeLaws H) (i : K →+* A) (v : FinPlace ℚ)
    (w : PPlace K v.resPrime.val) : ℝ :=
  ∫ q, readPlace H i v w q ∂(ν v : Measure (Pair H v))

omit [NumberField K] in
theorem primeCost_nn (ν : PrimeLaws H) (i : K →+* A) (T : Test K) (ht : 0 < t)
    (v : FinPlace ℚ) : 0 ≤ primeCost ν i T ht v :=
  integral_nonneg (damage_nn i T ht)

theorem mass_eq (ν : PrimeLaws H) (i : K →+* A) (v : FinPlace ℚ)
    (w : PPlace K v.resPrime.val) :
    placeMass ν i v w = (ν v : Measure (Pair H v)).real (event H i v w) := by
  unfold placeMass readPlace
  exact integral_indicator_one (fiber_clopen (H := H) (i := Rat.castHom A) i w).isClosed.measurableSet

end
end Erdos366.Prices.Laws
