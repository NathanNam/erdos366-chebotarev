import U211Height
import U211Dom

namespace Erdos366.Prices.Torus
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {A K ν X : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
variable [Field K] [NumberField K] [Fintype X] [Finite ν]
variable {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A} {H : Family ν A}
variable {L : Layout Plane X} {P : X → MvPolynomial ν K} {t : ℝ}

def polyLoss (H : Family ν A) (F : ∀ v : FinPlace ℚ, LocalPair A v t → Family ν A)
    (L : Layout Plane X) (U : X → MvPolynomial ν A) (w : ν → ℝ)
    (v : FinPlace ℚ) (q : LocalPair A v t) : ℝ :=
  polyValue H L U w - polyValue (F v q) L U w

variable {I : (K →+* ℂ) → Type} [∀ σ, Fintype (I σ)]

/-- One actual integral coefficient test supplies a simultaneous bound
at every supported pair and the required height estimate at infinity. -/
theorem common_test (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (ht : 0 < t) (h : IsGauss (planar G (trivAV_ultra A)) H)
    {F : ∀ v : FinPlace ℚ, LocalPair A v t → Family ν A}
    (hF : ∀ v q, IsGauss q.price (F v q))
    (i : K →+* A) {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hP : P ≠ 0) (hint : ∀ x d, IsIntegral ℤ ((P x).coeff d))
    {D : ℕ} (hD : ∀ x, ((MvPolynomial.map i ∘ P) x).totalDegree ≤ D)
    (w : ν → ℝ) (μ : ∀ σ, I σ → ℝ) (u : ∀ σ, I σ → ν → ℝ)
    (hμ : ∀ σ j, 0 ≤ μ σ j)
    {C : ℝ} (hc : ∀ σ, (∑ j, μ σ j) ≤ C) (h1 : 1 ≤ C) {M : (K →+* ℂ) → ℝ}
    (hf : onCircles P (fun σ => ∑ j, μ σ j • u σ j) M) {n : ℕ} (hn : 0 < n) :
    let U := MvPolynomial.map i ∘ P
    let E := overhead s D (Nat.card ν) n
    ∃ T : Test A, hInfinity T ≤ n * (listCost H L U w μ u M + 2 * (C * |E|)) ∧
      ∀ (v : FinPlace ℚ) (q : LocalPair A v t),
        q ∈ (induced ρ ht v : Measure (LocalPair A v t)).support →
        0 ≤ polyLoss H F L U w v q ∧ polyLoss H F L U w v q ≤ gap G T q / n + 2 * (C * |E|) := by
  dsimp only
  have hu := map_ne_zero i i.injective hP
  obtain ⟨d,hne,_,hshift,hlocal⟩ := Torus.select h hs hL hu hD w hn
  rw [map_coeff_power] at hne hlocal
  have hnz : coeff (tpow P n) d ≠ 0 := by
    intro he
    apply hne
    funext x
    simp [he]
  refine ⟨_, coefficient_height i L hint H w μ u hμ hc hf n d hnz _ hshift, fun v q hq => ⟨?_,?_⟩⟩
  · exact sub_nonneg.mpr (polynomial_dom hi hd ht hq h (hF v q) L hu (map_integral i P hint) w)
  · have he : overhead s D (Nat.card ν) n ≤ C * |overhead s D (Nat.card ν) n| :=
      (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) h1)
    exact (hlocal (hF v q)).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he zero_le_two))

end
end Erdos366.Prices.Torus
