import L211Finite
import L211Uncap
import L211Integrable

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

/-- The finite set of denominator primes may depend on the cap and
the margin. It is independent of the tensor power. -/
theorem send_margin (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hb : Budget G ρ) (ht : 0 < t) (hR : ∀ v q, IsGauss q.price (R v q))
    (hf : ∀ v, Integrable (polyLoss H R L (MvPolynomial.map i ∘ T) w v)
      (induced ρ ht v : Measure (LocalPair Qbar v t)))
    (hnn : ∀ v, ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair Qbar v t)),
      0 ≤ polyLoss H R L (MvPolynomial.map i ∘ T) w v q)
    (ha : Assembles G H J)
    (hnz : T ≠ 0) (hint : ∀ x e, IsIntegral ℤ ((T x).coeff e))
    (hD : ∀ x, (T x).totalDegree ≤ D) (hv : ∀ v, valid T t D v (p v))
    (S : Finset Nat.Primes) (M : ℝ) (hM : 0 ≤ M) :
    (∑ j ∈ S, ∫ q, min (polyLoss H R L (MvPolynomial.map i ∘ T) w (primeIndex.symm j) q) M
      ∂(induced ρ ht (primeIndex.symm j) : Measure _)) ≤
        mean (costs i H J L T w p t) := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨U₀,hU₀⟩ := cover K S
  let B := mean (costs i H J L T w p t)
  let C := mean (mass p)
  have hlim : Tendsto (fun δ : ℝ => B + δ*C) (𝓝[>] 0) (𝓝 B) := by
    simpa only [zero_mul,add_zero,id_eq] using
      (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).mul_const C).const_add B
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  obtain ⟨a,F,U,hcon,hsub,hu,h⟩ := ha i L s hs hL T hnz hint D hD w t δ ht hδ p hv U₀
  obtain ⟨E,P,_,he,hav,hpow⟩ := h (request U a M t)
  refine ge_of_tendsto (send_power t B δ C D (group S P a).card (Nat.card ν) K s) ?_
  filter_upwards [hpow] with n hn
  obtain ⟨hn,m,c,hc,d,hres⟩ := hn
  exact single_power hi hd hb ht hR hf hnn hδ hn hM hs hL hv hcon
    (fun z hz => hsub (hU₀ z hz)) hu he hav hc hres

/-- The global prime sum in the one-variable, archimedean case.
This includes both existence of the expectations and convergence of the sum. -/
theorem total [Finite ν] (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hb : Budget G ρ) (ht : 0 < t) (hR : ∀ v q, IsGauss q.price (R v q))
    (hH : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (ha : Assembles G H J)
    (hnz : T ≠ 0) (hint : ∀ x e, IsIntegral ℤ ((T x).coeff e))
    (hD : ∀ x, (T x).totalDegree ≤ D) (hv : ∀ v, valid T t D v (p v)) :
    let f := polyLoss H R L (MvPolynomial.map i ∘ T) w
    (∀ v, Integrable (f v) (induced ρ ht v : Measure (LocalPair Qbar v t))) ∧
    Summable (fun v => ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ∧
    (∑' v, ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ≤
      mean (costs i H J L T w p t) := by
  obtain ⟨hf,hnn⟩ := regular hi hd hb ht hH hR i L hnz hint w
  obtain ⟨h1,h2,h3⟩ := uncap ht _ hf hnn
    (send_margin hi hd hb ht hR hf hnn ha hnz hint hD hv)
  rw [mul_div_cancel₀ _ ht.ne'] at h3
  exact ⟨h1,h2,h3⟩

end
end Erdos366.Prices.LocalCost
