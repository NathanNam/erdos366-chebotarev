import C211State
import C211LowLimit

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

variable [Finite ν] [Finite X]
variable {P : X → MvPolynomial ν A} {S : X → MvPolynomial (Option ν) A}
variable {formal : I → Bool}

/-- The price at a shifted formal state bounds a *single* coefficient
of S to the nth tensor power, normalized at the weights of P. -/
theorem single_term (hJ : IsGauss (planar G (trivAV_ultra A)) J)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hn : 0 < n)
    (hS : S ≠ 0) (hD : ∀ x, (S x).totalDegree ≤ D)
    {b : ℕ} (hb : coeff (tpow S n) (extend d b) ≠ 0)
    (r : Option ν → ℝ) (hc : polyValue J L S (pad w + r) +
        wt (extend d b) r / n ≤ C - δ) :
    (planar G (trivAV_ultra A)).real (L.pow n) (coeff (tpow S n) (extend d b)) ≤
      wt d w + n * (C - δ + overhead s D (Nat.card ν + 1) n) := by
  have ha := score_le (planar G (trivAV_ultra A)) L hS (pad w + r) (mem_active.mpr hb)
  rw [map_add, wt_pad, ← sub_sub, sub_div] at ha
  have hg := (abs_le.mp (gauss_estimate hJ hs hL hS hD (pad w + r) hn)).1
  have ho : Nat.card (Option ν) = Nat.card ν + 1 := by
    let := Fintype.ofFinite ν
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]
  rw [ho] at hg
  rw [add_comm, ← sub_le_iff_le_add, ← div_le_iff₀' (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
  linarith only [ha,hg,hc]

theorem discard_sum (hJ : IsGauss (planar G (trivAV_ultra A)) J)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hn : 0 < n)
    (hS : S ≠ 0) (hD : ∀ x, (S x).totalDegree ≤ D)
    (he : 2 * overhead s D (Nat.card ν) n < δ)
    (hshift : ∀ r : ν → ℝ, -(wt d r) ≤ n * (polyValue H L P (w + r) -
      polyValue H L P w + 2 * overhead s D (Nat.card ν) n))
    (hu : ∀ j, formal j = false → u j none = 0)
    (hne : ∑ b ∈ removed d n D (polyValue H L P w) δ (prices H J L P S w formal u) u,
        coeff (tpow S n) (extend d b) ≠ 0) :
    (planar G (trivAV_ultra A)).real (L.pow n)
      (∑ b ∈ removed d n D (polyValue H L P w) δ (prices H J L P S w formal u) u,
        coeff (tpow S n) (extend d b)) ≤
      wt d w + n * (polyValue H L P w - δ + overhead s D (Nat.card ν + 1) n)
        + circleWidth s * Real.log ((n * D + 1 : ℕ) : ℝ) := by
  refine low_sum_range hs ((L.supp_pow n).trans hL) (Finset.filter_subset _ _) hne ?_
  intro b hb hne'
  obtain ⟨j,_,hj⟩ := formal_witness hn he hshift hu (Finset.mem_filter.mp hb).2
  exact single_term hJ hs hL hn hS hD hne' (u j) hj


end
end Erdos366.Prices.Cut
