import B211Result

namespace Erdos366.Prices.Other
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

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}
variable {U : Finset (FinPlace K)} {P : Finset Nat.Primes}
variable {m : ℕ} {c : Place K → K}
variable {A : Type} [Field A] [Fintype X]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A} {i : K →+* A}
variable {s : Finset Plane} {w : ν → ℝ} {d : ν →₀ ℕ}
variable {T : X → MvPolynomial ν K}
variable {p : InfinitePlace K → Present K X ν}

theorem pass (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hc : Control (fun v => (p v).S) D a F)
    (hmc : ChoiceAt U P a n m F E δ t c)
    (hT : ∀ x e, IsIntegral ℤ ((T x).coeff e))
    (hp : Picked i G H L T w s D n d) (hw : Works i G H J L T w D n d δ)
    (hv : ∀ v, valid T t D v (p v))
    (hr : circleWidth s * Real.log ((infinity K).card + 1 : ℝ) < n * (δ/2))
    (hn : 0 < n) (ht : 0 < t) (hδ : 0 < δ)
    (he : ∀ v, -t*E ≤ amount i H J L T w (p v) t) :
    Result i H J L T w p G s U P a D n m E δ t d c := by
  have hf := apply_choice hc hmc hT i H J L w d
  obtain ⟨hnz, hg⟩ := preserve hs hL hp hw hv hr c
  refine ⟨hp,hw,hf,hnz,hg,fun v => ?_⟩
  obtain ⟨hS,hD,hM⟩ := hv v
  obtain ⟨_,hres,_,hcost⟩ := hw (p v).S hS hD (p v).formal (p v).u (p v).shift_zero
  refine transfer v hn ht hnz hres (hf.2.1 v) ?_ ?_
  · exact (he v).trans ((le_add_of_nonneg_right (mul_nonneg hδ.le
      (Finset.sum_nonneg fun j _ => (p v).nonneg j))).trans
      (le_add_of_nonneg_right (overhead_pos t D n ht)))
  intro _
  rw [norm_inf]
  exact hcost v.embedding (p v).mass t (p v).M ht (p v).nonneg hM

/-- One exponential error rate suffices even when some target log
bounds are negative. It may be increased by any requested amount. -/
theorem choose_rate (g : InfinitePlace K → ℝ) (ht : 0 < t) (E₀ : ℝ) :
    ∃ E : ℝ, 0 < E ∧ E₀ ≤ E ∧ ∀ v, -t*E ≤ g v := by
  let b := ∑ v, |g v / t|
  have hb : 0 ≤ b := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have he : 0 < |E₀| + 1 := by positivity
  refine ⟨b + (|E₀|+1),add_pos_of_nonneg_of_pos hb he,
    (le_abs_self E₀).trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_add_of_nonneg_left hb)),fun v => ?_⟩
  have hl : -(g v / t) ≤ b :=
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun v => |g v / t|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ v))
  have hh := hl.trans (le_add_of_nonneg_right he.le)
  rw [← neg_div,div_le_iff₀ ht] at hh
  linarith only [hh]


end
end Erdos366.Prices.Other
