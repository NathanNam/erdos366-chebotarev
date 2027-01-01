import U211Unit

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
open NumberField
open scoped ComplexConjugate
local notation "Qbar" => AlgebraicClosure ℚ
variable {K ν X : Type} [Field K] [NumberField K] [Fintype X] [Finite ν]
variable {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
variable {H : Family ν Qbar} {L : Layout Plane X} {t : ℝ}
variable {F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}
variable {I : InfinitePlace K → Type} [∀ v, Fintype (I v)]

theorem avg_places (f : InfinitePlace K → ℝ) :
    (Module.finrank ℚ K : ℝ)⁻¹ * (∑ σ : K →+* ℂ, f (InfinitePlace.mk σ)) =
      ∑ v : InfinitePlace K, (Place.inf v).weight * f v := by
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk
    (fun σ => f (InfinitePlace.mk σ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have eq (σ : K →+* ℂ) (h : σ ∈ ({σ | InfinitePlace.mk σ = v} : Finset _)) :
      f (InfinitePlace.mk σ) = f v := congrArg f (Finset.mem_filter.mp h).2
  rw [Finset.sum_congr rfl eq, Finset.sum_const, InfinitePlace.card_filter_mk_eq,
    nsmul_eq_mul, Place.weight, Place.deg_inf, div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹, mul_assoc]

omit [NumberField K] [Finite ν] in
theorem representative (P : X → MvPolynomial ν (𝓞 K))
    (r : InfinitePlace K → ν → ℝ) (M : InfinitePlace K → ℝ)
    (hf : ∀ (v : InfinitePlace K) (z : ν → ℂ), (∀ j, ‖z j‖ = Real.exp (r v j)) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ (v.embedding.comp (algebraMap (𝓞 K) K)) z (P x)‖ ^ 2)
        ≤ Real.exp (M v)) :
    onCircles (fromIntegers P) (fun σ => r (InfinitePlace.mk σ))
      (fun σ => M (InfinitePlace.mk σ)) := by
  intro σ z hz
  apply square_exp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [fromIntegers_eval]
  rcases InfinitePlace.embedding_mk_eq σ with e | e
  · simpa only [e] using hf (InfinitePlace.mk σ) z hz
  · have hh := hf (InfinitePlace.mk σ) (fun j => conj (z j))
      (by simpa only [Complex.norm_conj] using hz)
    rw [e] at hh
    have hn (x : X) :
        ‖MvPolynomial.eval₂ ((ComplexEmbedding.conjugate σ).comp (algebraMap (𝓞 K) K))
            (fun j => conj (z j)) (P x)‖ =
        ‖MvPolynomial.eval₂ (σ.comp (algebraMap (𝓞 K) K)) z (P x)‖ := by
      have eq := MvPolynomial.eval₂_comp_left (starRingEnd ℂ)
        (σ.comp (algebraMap (𝓞 K) K)) z (P x)
      exact (congrArg norm eq).symm.trans (Complex.norm_conj _)
    simpa only [hn] using hh

omit [NumberField K] [Finite ν] in
theorem combine_radii (m : ∀ v, I v → ℝ) (u : ∀ v, I v → ν → ℝ) (v : InfinitePlace K) :
    (∑ j, (m v j / t) • u v j) = t⁻¹ • ∑ j, m v j • u v j := by
  simp only [Finset.smul_sum, smul_smul, div_eq_inv_mul]


end
end Erdos366.Prices.Torus
