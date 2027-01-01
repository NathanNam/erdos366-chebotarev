import C211Rule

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

variable [Finite X]
variable {P : X → MvPolynomial ν A} {S : X → MvPolynomial (Option ν) A}
variable {formal : I → Bool}

def prices (H : Family ν A) (J : Family (Option ν) A) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (S : X → MvPolynomial (Option ν) A)
    (w : ν → ℝ) (formal : I → Bool) (u : I → Option ν → ℝ) (j : I) : ℝ :=
  if formal j then polyValue J L S (pad w + u j)
  else polyValue H L P (w + u j ∘ some)

/-- Selection for P rules out discarding the entire group in an
evaluated state. The cut uses a weak inequality, so the strict margin matters. -/
theorem evaluated (hn : 0 < n) {E : ℝ} (he : 2*E < δ)
    (hshift : ∀ r : ν → ℝ, -(wt d r) ≤ n *
      (polyValue H L P (w + r) - polyValue H L P w + 2*E))
    {r : Option ν → ℝ} (hr : r none = 0) (b : ℕ) :
    polyValue H L P w - δ < polyValue H L P (w + r ∘ some) +
      wt (extend d b) r / n := by
  rw [wt_extend,hr,mul_zero,zero_add]
  have hx := hshift (r ∘ some)
  have hd := (div_le_iff₀' (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mpr hx
  rw [neg_div] at hd
  linarith only [he,hd]

theorem formal_witness (hn : 0 < n) {E : ℝ} (he : 2*E < δ)
    (hshift : ∀ r : ν → ℝ, -(wt d r) ≤ n *
      (polyValue H L P (w + r) - polyValue H L P w + 2*E))
    (hu : ∀ j, formal j = false → u j none = 0) {b : ℕ}
    (hb : ¬ keep d n (polyValue H L P w) δ (prices H J L P S w formal u) u b) :
    ∃ j, formal j = true ∧
      polyValue J L S (pad w + u j) + wt (extend d b) (u j) / n ≤ polyValue H L P w - δ := by
  obtain ⟨j,hj⟩ := not_forall.mp hb
  unfold prices at hj
  split at hj
  · exact ⟨j,by assumption, le_of_not_gt hj⟩
  · exact (hj (evaluated hn he hshift (hu j (by simpa using ‹¬ formal j = true›)) b)).elim


end
end Erdos366.Prices.Cut
