import L211Limit

namespace Erdos366.Prices.LocalCost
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
open Erdos366.Prices.Other

local notation "Qbar" => AlgebraicClosure ℚ
variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}
variable {U : Finset (FinPlace K)} {P : Finset Nat.Primes}
variable {m : ℕ} {c : Place K → K}
variable [Fintype X]
variable {G : Functional circleWidth (trivAV Qbar)} {L : Layout Plane X}
variable {H : Family ν Qbar} {J : Family (Option ν) Qbar} {i : K →+* Qbar}
variable {s : Finset Plane} {w : ν → ℝ} {d : ν →₀ ℕ}
variable {T : X → MvPolynomial ν K}
variable {p : InfinitePlace K → Present K X ν}
variable {ρ : PairLaws Qbar} {u : FinPlace ℚ} {q : LocalPair Qbar u t}
variable {M r : ℝ}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}
variable {S : Finset Nat.Primes}


/-- Dropping arbitrary events at any finite set of primes can only
reduce the nonnegative total loss. Integrate with the original law. -/
theorem select_events (ht : 0 < t)
    (f : ∀ v : FinPlace ℚ, LocalPair Qbar v t → ℝ)
    (hf : ∀ v, Integrable (f v) (induced ρ ht v : Measure (LocalPair Qbar v t)))
    (hn : ∀ v, ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair Qbar v t)), 0 ≤ f v q)
    (hS : Summable (fun v => ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))))
    (I : Finset (FinPlace ℚ)) (B : ∀ v, Set (LocalPair Qbar v t)) :
    (∑ v ∈ I, ∫ q in B v, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ≤
      ∑' v, ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t)) := by
  refine le_trans ?_ (hS.sum_le_tsum I (fun v _ => integral_nonneg_of_ae (hn v)))
  refine Finset.sum_le_sum fun v _ => ?_
  exact integral_mono_measure Measure.restrict_le_self (hn v) (hf v)

/-- The only analytic input supplied by the user of the ordinary comparison:
one shifted torus bound at each infinite place. -/
def admissible (T : X → MvPolynomial ν K) (t : ℝ)
    (v : InfinitePlace K) (p : Present K X ν) : Prop :=
  atOne p.S = T ∧
  (∀ z : Option ν → ℂ, (∀ j, ‖z j‖ = Real.exp ((t⁻¹ • ∑ a, p.mass a • p.u a) j)) →
    Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding z (p.S x)‖ ^ 2) ≤ Real.exp p.M)

theorem get_degree (hv : ∀ v, admissible T t v (p v)) :
    ∃ D : ℕ, (∀ x, (T x).totalDegree ≤ D) ∧ ∀ v, valid T t D v (p v) := by
  let f (v) := Finset.univ.sup fun x => ((p v).S x).totalDegree
  let g (x) := (T x).totalDegree
  refine ⟨max (Finset.univ.sup g) (Finset.univ.sup f),fun x =>
    (Finset.le_sup (f := g) (Finset.mem_univ x)).trans (le_max_left _ _), fun v =>
    ⟨(hv v).1,fun x => ?_,(hv v).2⟩⟩
  exact (Finset.le_sup (f := fun x => ((p v).S x).totalDegree) (Finset.mem_univ x)).trans
    ((Finset.le_sup (f := f) (Finset.mem_univ v)).trans (le_max_right _ _))

end
end Erdos366.Prices.LocalCost
