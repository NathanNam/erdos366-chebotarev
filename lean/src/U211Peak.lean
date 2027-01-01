import I25End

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
variable {A ν X : Type} [Field A] [Finite ν] [Finite X]
variable {v : AbsoluteValue A ℝ} {Q : PlanePrice v} {H : Family ν A}
variable {L : Layout Plane X} {P : X → MvPolynomial ν A}

def polyValue (H : Family ν A) (L : Layout Plane X) (P : X → MvPolynomial ν A)
    (w : ν → ℝ) : ℝ := (H.price w).real L (insertPoly ∘ P)

def overhead (s : Finset Plane) (D k n : ℕ) : ℝ :=
  circleWidth s / n * Real.log (Nat.choose (n * D + k) k)

theorem gauss_estimate (h : IsGauss Q H)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hP : P ≠ 0) {D : ℕ} (hD : ∀ x, (P x).totalDegree ≤ D)
    (w : ν → ℝ) {n : ℕ} (hn : 0 < n) :
    |polyValue H L P w - approx Q L P hP w n| ≤ overhead s D (Nat.card ν) n := by
  have he := h.2.2.2.1 w (Function.Embedding.refl ν) hs hL P hP D hD n hn
  simpa [polyValue, overhead, Function.Embedding.coe_refl, MvPolynomial.rename_id] using he

omit [Finite ν] in
theorem score_le (Q : PlanePrice v) (L : Layout Plane X) (hP : P ≠ 0)
    (w : ν → ℝ) {n : ℕ} {d : ν →₀ ℕ} (hd : d ∈ active (tpow P n)) :
    (Q.real (L.pow n) (coeff (tpow P n) d) - wt d w) / n ≤ approx Q L P hP w n :=
  div_le_div_of_nonneg_right (Finset.le_sup' (f := fun e =>
    Q.real (L.pow n) (coeff (tpow P n) e) - wt e w) hd) (Nat.cast_nonneg n)

omit [Finite ν] in
theorem maximizer (Q : PlanePrice v) (L : Layout Plane X) (hP : P ≠ 0)
    (w : ν → ℝ) (n : ℕ) :
    ∃ d ∈ active (tpow P n),
      approx Q L P hP w n = (Q.real (L.pow n) (coeff (tpow P n) d) - wt d w) / n := by
  obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup'
    (active_nonempty (power_ne hP n)) (fun e => Q.real (L.pow n) (coeff (tpow P n) e) - wt e w)
  exact ⟨d,hd,congrArg (fun x : ℝ => x / n) he⟩

end
end Erdos366.Prices.Torus
