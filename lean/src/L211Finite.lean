import L211Mean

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


/-- Finite prime sum with a cap, at a single admissible tensor power. -/
theorem single_power (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hb : Budget G ρ) (ht : 0 < t) (hR : ∀ v q, IsGauss q.price (R v q))
    (hf : ∀ v, Integrable (polyLoss H R L (MvPolynomial.map i ∘ T) w v)
      (induced ρ ht v : Measure (LocalPair Qbar v t)))
    (hnn : ∀ v, ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair Qbar v t)),
      0 ≤ polyLoss H R L (MvPolynomial.map i ∘ T) w v q)
    (hδ : 0 < δ) (hn : 0 < n) (hM : 0 ≤ M)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hv : ∀ v, valid T t D v (p v))
    (hcon : Control (fun v => (p v).S) D a F)
    (hset : ∀ z : FinPlace K, z.resPrime ∈ S → z ∈ U)
    (hu : ∀ z : FinPlace K, z.resPrime.val ∣ a → z ∈ U)
    (he : request U a M t ≤ E) (hav : Avoids U P)
    (hc : ChoiceAt U P a n m F E δ t c)
    (hres : Result i H J L T w p G s U P a D n m E δ t d c) :
    (∑ j ∈ S, ∫ q, min (polyLoss H R L (MvPolynomial.map i ∘ T) w (primeIndex.symm j) q) M
      ∂(induced ρ ht (primeIndex.symm j) : Measure _)) ≤
        mean (costs i H J L T w p t) + δ * mean (mass p) +
        overheadAux t D n + t / n * Real.log 2 +
        (group S P a).card * penalty K s D (Nat.card ν) n := by
  let V := coeff (tpow T n) d
  let Z := cuts i H J L T w p D n d δ
  let W := corrected (infinity K) c V Z
  let N := a^n*m
  have hN : 0 < N := Nat.mul_pos (pow_pos hcon.1 n) hc.1
  have hw : W ≠ 0 := hres.2.2.2.1
  have hnw : (N:K) • W ≠ 0 := smul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') hw
  have hint : ∀ x, IsIntegral ℤ ((N:K) * W x) := hres.2.2.1.1
  let Y := liftTest i ⟨Fin n → X, inferInstance, L.pow n,(N:K) • W,hnw,hint⟩
  let f := polyLoss H R L (MvPolynomial.map i ∘ T) w
  have hfm (v : FinPlace ℚ) : Integrable (fun q => min (f v q) M)
      (induced ρ ht v : Measure (LocalPair Qbar v t)) :=
    (hf v).inf (integrable_const M)
  refine (finite_budget hi hd hb ht (fun v q => min (f v q) M) hfm Y hn hN
    S (group S P a) (contains ..) (divisors hcon.1 S hc) (e := penalty K s D (Nat.card ν) n)
    ?_).trans (add_le_add_left (infinity_bound hres hw hN hnw hint) _)
  intro j hj
  let u := primeIndex.symm j
  have hsupp : ∀ᵐ q ∂(induced ρ ht u : Measure (LocalPair Qbar u t)),
      q ∈ (induced ρ ht u : Measure (LocalPair Qbar u t)).support :=
    ae_iff.mpr ((hi u).2 t ht).1
  filter_upwards [hsupp, hnn u] with q hq hpos
  have hcanc : gap G Y q + t * Real.log (u.abv (N:ℚ)) = loss G i (L.pow n) W q :=
    cleared G i _ W hw hN hnw hint q
  rw [hcanc]
  exact point hi hd ht hq (hR u q) hpos hδ hn hM hs hL hv hcon hset hu he hav hc hres
    hj (primeIndex.apply_symm_apply j)

end
end Erdos366.Prices.LocalCost
