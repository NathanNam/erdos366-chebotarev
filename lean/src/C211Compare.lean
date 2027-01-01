import C211Strict
import C211Scale
import C211Interval

namespace Erdos366.Prices.Cut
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

variable {K A X ν I : Type} [Field K] [Field A]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A}
variable {n D : ℕ} {d : ν →₀ ℕ} {w : ν → ℝ} {s : Finset Plane}
variable {t C δ M : ℝ} {c : I → ℝ} {u : I → Option ν → ℝ}

variable [Finite ν] [Fintype X]
variable {P : X → MvPolynomial ν K} {S : X → MvPolynomial (Option ν) K}
variable {i : K →+* A} {formal : I → Bool}

/-- One variable, specialized at one. The correction and remainder are
formed over the original field. The same choice precedes the embedding,
number of states, masses and norm bound. -/
def Works (i : K →+* A) (G : Functional circleWidth (trivAV A))
    (H : Family ν A) (J : Family (Option ν) A) (L : Layout Plane X)
    (P : X → MvPolynomial ν K) (w : ν → ℝ) (D n : ℕ) (d : ν →₀ ℕ) (δ : ℝ) : Prop :=
  ∀ (S : X → MvPolynomial (Option ν) K), atOne S = P → (∀ x, (S x).totalDegree ≤ D) →
    ∀ {I : Type} [Fintype I] (formal : I → Bool) (u : I → Option ν → ℝ),
    (∀ j, formal j = false → u j none = 0) →
    let C := polyValue H L (MvPolynomial.map i ∘ P) w
    let c := prices H J L (MvPolynomial.map i ∘ P) (MvPolynomial.map i ∘ S) w formal u
    let V := coeff (tpow P n) d
    let R := correction S n d (removed d n D C δ c u)
    (R ≠ 0 → (planar G (trivAV_ultra A)).real (L.pow n) (i ∘ R) + n * (δ / 2) <
      (planar G (trivAV_ultra A)).real (L.pow n) (i ∘ V)) ∧
    (V - R ≠ 0) ∧
    (∀ b ∈ removed d n D C δ c u, ∃ j, formal j = true ∧
      c j + wt (extend d b) (u j) / n ≤ C - δ) ∧
    ∀ (σ : K →+* ℂ) (m : I → ℝ) (t M : ℝ), 0 < t → (∀ j, 0 ≤ m j) →
    (∀ z : Option ν → ℂ, (∀ a, ‖z a‖ = Real.exp ((t⁻¹ • ∑ j, m j • u j) a)) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ σ z (S x)‖ ^ 2) ≤ Real.exp M) →
    t / n * Real.log (Real.sqrt (∑ x, ‖σ ((V - R) x)‖ ^ 2)) ≤
      t*M + (∑ j, m j * (c j - C)) + δ * (∑ j, m j) + overheadAux t D n

theorem compare_one (hJ : IsGauss (planar G (trivAV_ultra A)) J)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hn : 0 < n)
    (hp : Picked i G H L P w s D n d) (hP : P ≠ 0) (hδ : 0 < δ)
    (he : 2 * overhead s D (Nat.card ν) n < δ)
    (hg : n * (overhead s D (Nat.card ν) n + overhead s D (Nat.card ν + 1) n)
      + circleWidth s * Real.log ((n * D + 1 : ℕ) : ℝ) < n * (δ / 2)) :
    Works i G H J L P w D n d δ := by
  intro S hS hD I _ formal u hu
  let C := polyValue H L (MvPolynomial.map i ∘ P) w
  let c := prices H J L (MvPolynomial.map i ∘ P) (MvPolynomial.map i ∘ S) w formal u
  let V := coeff (tpow P n) d
  let R := correction S n d (removed d n D C δ c u)
  have hl : R ≠ 0 → (planar G (trivAV_ultra A)).real (L.pow n) (i ∘ R) + n * (δ / 2) <
      (planar G (trivAV_ultra A)).real (L.pow n) (i ∘ V) :=
    strict_price hJ hs hL hn hp hP hS hD he hu hg
  have hv : V ≠ 0 := hp.1
  have hr : V - R ≠ 0 := by
    intro hx
    have eq := sub_eq_zero.mp hx
    have hq := hl (eq ▸ hv)
    rw [← eq] at hq
    exact (not_lt_of_ge (le_add_of_nonneg_right (by positivity))) hq
  refine ⟨hl, hr, ?_, ?_⟩
  · intro b hb
    obtain ⟨j,hj,hk⟩ := formal_witness hn he hp.2.2.1 hu (Finset.mem_filter.mp hb).2
    exact ⟨j,hj,by simpa only [prices,hj,↓reduceIte] using hk⟩
  intro σ m t M ht hm hf
  have hb := surviving_sum σ m ht hn hm hf hD d c C δ
  rw [hS] at hb
  have ht' : 0 < ∑ x, ‖σ ((V - R) x)‖ ^ 2 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (embed_ne σ hr)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨x,Finset.mem_univ x,pow_pos (norm_pos_iff.mpr hx) 2⟩
  exact normalized ht hn m (Real.sqrt_pos.mpr ht') hb


end
end Erdos366.Prices.Cut
