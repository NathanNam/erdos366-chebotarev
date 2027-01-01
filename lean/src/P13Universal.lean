import P13Common
import P13Regular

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

/-- Regularize once per rational place. All fields, places and losses
are still read by continuous real functions on the compact sample space. -/
theorem universal (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ (H : ColdPrice A) (ν : PrimeLaws H),
      (∀ v, (ν v : Measure (Pair H v)) ((ν v : Measure (Pair H v)).support)ᶜ = 0) ∧
      ∀ {K : Type} [Field K] [NumberField K] (i : K →+* A),
        (∀ (v : FinPlace ℚ) (w : PPlace K v.resPrime.val),
          (ν v : Measure (Pair H v)).real (event H i v w) = w.val.place.weight) ∧
        ∀ (T : Test K) (t : ℝ) (ht : 0 < t), Summable (primeCost ν i T ht) ∧
          ∑' v, primeCost ν i T ht v ≤ t * Price.arch T.entries := by
  obtain ⟨H,hH⟩ := one_field A
  obtain ⟨ρ,hρ⟩ := fits_all hH
  choose ν hν using fun v => regular_law (ρ v)
  refine ⟨H,ν,fun v => (hν v).2,?_⟩
  intro K _ _ i
  obtain ⟨hm,hb⟩ := hρ i
  constructor
  · intro v w
    rw [← mass_eq]
    exact ((hν v).1 _ (readPlace_cont i w)).trans (hm v w)
  · intro T t ht
    have he : primeCost ν i T ht = primeCost ρ i T ht :=
      funext fun v => (hν v).1 _ (damage_cont i T ht)
    rw [he]
    exact sum_bound (primeCost_nn ρ i T ht) (hb T t ht)

end
end Erdos366.Prices.Laws
