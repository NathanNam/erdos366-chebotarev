import U211Measure
import U211Sum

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
local notation "Qbar" => AlgebraicClosure ℚ
variable {K ν X : Type} [Field K] [NumberField K] [Fintype X] [Finite ν]
variable {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
variable {H : Family ν Qbar} {L : Layout Plane X} {t : ℝ}
variable {F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}

/-- Integrability and summability are included, so the result contains
the actual prime sum rather than a default value for a divergent series. -/
def LossBound (ρ : PairLaws Qbar) (ht : 0 < t)
    (f : ∀ v : FinPlace ℚ, LocalPair Qbar v t → ℝ) (M : ℝ) : Prop :=
  (∀ v, Integrable (f v) (induced ρ ht v : Measure (LocalPair Qbar v t))) ∧
  Summable (fun v => ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ∧
  (∑' v, ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ≤ t * M

variable {I : (K →+* ℂ) → Type} [∀ σ, Fintype (I σ)]

/-- Windows B:shift with normalized masses, after averaging
the separate complex embedding contributions and summing over all primes. -/
theorem finite_shifts (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (hb : Budget G ρ)
    (ht : 0 < t) (h : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (hF : ∀ v q, IsGauss q.price (F v q))
    (i : K →+* Qbar) (L : Layout Plane X) {P : X → MvPolynomial ν K}
    (hP : P ≠ 0) (hint : ∀ x d, IsIntegral ℤ ((P x).coeff d))
    (w : ν → ℝ) (μ : ∀ σ, I σ → ℝ) (u : ∀ σ, I σ → ν → ℝ)
    (hμ : ∀ σ j, 0 ≤ μ σ j) {M : (K →+* ℂ) → ℝ}
    (hf : onCircles P (fun σ => ∑ j, μ σ j • u σ j) M) :
    LossBound ρ ht (polyLoss H F L (MvPolynomial.map i ∘ P) w)
      (listCost H L (MvPolynomial.map i ∘ P) w μ u M) := by
  let D := Finset.univ.sup fun x => ((MvPolynomial.map i ∘ P) x).totalDegree
  have hD (x : X) : ((MvPolynomial.map i ∘ P) x).totalDegree ≤ D :=
    Finset.le_sup (f := fun y => ((MvPolynomial.map i ∘ P) y).totalDegree) (Finset.mem_univ x)
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  have he : Tendsto (overhead s D (Nat.card ν)) atTop (𝓝 0) :=
    error_zero (circleWidth s) D (Nat.card ν)
  let C := 1 + ∑ σ, ∑ j, μ σ j
  have hpos (σ) : 0 ≤ ∑ j, μ σ j := Finset.sum_nonneg fun j _ => hμ σ j
  have h1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg (fun σ _ => hpos σ))
  have hc (σ) : ∑ j, μ σ j ≤ C :=
    (Finset.single_le_sum (f := fun σ => ∑ j, μ σ j) (fun τ _ => hpos τ)
      (Finset.mem_univ σ)).trans (le_add_of_nonneg_left zero_le_one)
  have he' : Tendsto (fun n => C * |overhead s D (Nat.card ν) n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using he.abs.const_mul C
  refine sum_loss hi hd hb ht _
    (measurable_loss ht hF H L (map_ne_zero i i.injective hP) w) he' ?_
  intro n hn
  obtain ⟨T,hT,hq⟩ := common_test hi hd ht h hF i hs hL hP hint hD w μ u hμ hc h1 hf hn
  refine ⟨T,hT,fun v => ?_⟩
  have hsupp : ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair Qbar v t)),
      q ∈ (induced ρ ht v : Measure (LocalPair Qbar v t)).support :=
    ae_iff.mpr ((hi v).2 t ht).1
  exact hsupp.mono (hq v)

end
end Erdos366.Prices.Torus
