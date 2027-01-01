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
set_option maxHeartbeats 370000

/-- Keep the whole functional. Only the stated normalization is restricted. -/
def forgetToPrime (v : FinPlace ℚ) (u : PPlace F v.resPrime.val)
    (P : Family H j 1) : Pair H v where
  av := (P u.val).av
  price := (P u.val).price
  upper := (P u.val).upper
  av_map x := by
    have hu : u.comap (Rat.castHom F) = (⟨v,rfl⟩ : PPlace ℚ v.resPrime.val) :=
      Subsingleton.elim ..
    have he := PPlace.abv_comap (Rat.castHom F) u x
    rw [hu] at he
    have hu' : u.val.abv (Rat.castHom F x) = v.abv x := he.symm
    have hh := (P u.val).av_map (Rat.castHom F x)
    rw [hu'] at hh
    simpa using hh

theorem continuous_forgetToPrime (u : PPlace F v.resPrime.val) :
    Continuous (fun P : Family H j 1 => forgetToPrime v u P) := by
  refine continuous_iff_continuousAt.mpr fun P => ?_
  apply sample_tendsto
  · intro x
    exact ((continuous_sample_av x).comp (continuous_apply u.val)).continuousAt
  · intro X _ L T
    exact ((continuous_sample_real L T).comp (continuous_apply u.val)).continuousAt

theorem place_test (u : PPlace F v.resPrime.val) (P : Family H j 1)
    (e : K →+* F) (w : PPlace K v.resPrime.val) :
    readPlace H (j.comp e) v w (forgetToPrime v u P) =
      if u.comap e = w then 1 else 0 := by
  have hm : forgetToPrime v u P ∈ event H (j.comp e) v (u.comap e) := by
    intro y
    rw [PPlace.abv_comap]
    exact ((P u.val).av_map (e y)).trans (Real.rpow_one _)
  unfold readPlace
  split
  · next h => subst w; exact Set.indicator_of_mem hm _
  · next h =>
      apply Set.indicator_of_notMem
      exact fun hw => h ((fiber_unique (forgetToPrime v u P) (j.comp e)).unique hm hw)

end
end Erdos366.Prices.Laws
