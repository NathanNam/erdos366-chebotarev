import P13Ambient
import P13Support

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

open OAI.NumberTheory.Beal

def includePair (q : Pair H v) : LocalPair A v 1 where
  place := q.av
  ultra := q.price.ultra
  over x := (q.av_map x).trans (Real.rpow_one _)
  av := q.av
  powered _ := (Real.rpow_one _).symm
  price := q.price

theorem include_cont : Continuous (fun q : Pair H v => includePair q) :=
  pair_cont (fun x => continuous_sample_av x) (fun L T => continuous_sample_real L T)

def changeScale (ht : 0 < t) (q : LocalPair A v 1) : LocalPair A v t where
  place := q.place
  ultra := q.ultra
  over := q.over
  av := powAbs q.av q.price.ultra ht
  powered x := by rw [powAbs_apply, q.powered, Real.rpow_one]
  price := dilatePrice q.price ht

theorem changeScale_val (q : LocalPair A v 1) (ht : 0 < t) [Finite X]
    (L : Layout Plane X) (T : X → A) :
    (changeScale ht q).price.val L T = scaleBot t (q.price.val (L.map (t⁻¹ • ·)) T) := rfl

theorem changeScale_real (q : LocalPair A v 1) (ht : 0 < t) [Finite X]
    (L : Layout Plane X) (T : X → A) :
    (changeScale ht q).price.real L T = t * q.price.real (L.map (t⁻¹ • ·)) T := by
  rw [FlexPrice.real,changeScale_val,FlexPrice.real]
  cases q.price.val (L.map (t⁻¹ • ·)) T <;> simp [scaleBot_coe]

theorem scale_cont (ht : 0 < t) :
    Continuous (fun q : LocalPair A v 1 => changeScale ht q) := by
  refine pair_cont (fun x => place_cont x) ?_
  intro X _ L T
  simp only [changeScale_real]
  exact continuous_const.mul (price_cont _ _)

theorem scale_motion (q : LocalPair A v 1) [Finite X] (L : Layout Plane X) (T : X → A) :
    Continuous fun t : Set.Ioi (0 : ℝ) =>
      (changeScale (Set.mem_Ioi.mp t.property) q).price.real L T := by
  simp only [changeScale_real]
  exact continuous_subtype_val.mul ((q.price.continuous_real_map L T).comp
    (continuous_pi fun x => (continuous_subtype_val.inv₀
      (fun t : Set.Ioi (0 : ℝ) => (Set.mem_Ioi.mp t.property).ne')).smul continuous_const))

abbrev PairLaws (A : Type) [Field A] [CharZero A] :=
  ∀ v : FinPlace ℚ, ProbabilityMeasure (LocalPair A v 1)

def liftLaws (ν : PrimeLaws H) : PairLaws A :=
  fun v => (ν v).map includePair

def induced (ρ : PairLaws A) (ht : 0 < t) (v : FinPlace ℚ) : ProbabilityMeasure (LocalPair A v t) :=
  (ρ v).map (changeScale ht)

theorem induced_eq (ν : PrimeLaws H) (ht : 0 < t) (v : FinPlace ℚ) :
    induced (liftLaws ν) ht v = (ν v).map (changeScale ht ∘ includePair) := by
  apply Subtype.ext
  simp only [induced,liftLaws]
  exact Measure.map_map (scale_cont ht).measurable include_cont.measurable

end
end Erdos366.Prices.Laws
