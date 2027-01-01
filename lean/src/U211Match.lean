import U211Peak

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

/-- One index is selected without knowing the later local functional or
any of the shifts of the archimedean radii. The two inequalities after
the absolute error are needed for different parts of the height bound. -/
theorem select (h : IsGauss Q H)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hP : P ≠ 0) {D : ℕ} (hD : ∀ x, (P x).totalDegree ≤ D)
    (w : ν → ℝ) {n : ℕ} (hn : 0 < n) :
    let E := overhead s D (Nat.card ν) n
    ∃ d : ν →₀ ℕ, let U := coeff (tpow P n) d
      U ≠ 0 ∧
      |polyValue H L P w - (Q.real (L.pow n) U - wt d w) / n| ≤ E ∧
      (∀ r : ν → ℝ, -(wt d r) ≤ n *
        (polyValue H L P (w + r) - polyValue H L P w + 2 * E)) ∧
      ∀ {u : AbsoluteValue A ℝ} {Q' : PlanePrice u} {H' : Family ν A}, IsGauss Q' H' →
        (Q'.real (L.pow n) U - wt d w) / n ≤ polyValue H' L P w + E ∧
        polyValue H L P w - polyValue H' L P w ≤
          (Q.real (L.pow n) U - Q'.real (L.pow n) U) / n + 2 * E := by
  dsimp only
  obtain ⟨d,hd,he⟩ := maximizer Q L hP w n
  have h0 := gauss_estimate h hs hL hP hD w hn
  rw [he] at h0
  have hh := (abs_le.mp h0).2
  refine ⟨d,mem_active.mp hd,h0,?_,?_⟩
  · intro r
    have h1 := (abs_le.mp (gauss_estimate h hs hL hP hD (w + r) hn)).1
    have h2 := score_le Q L hP (w + r) hd
    rw [map_add, ← sub_sub, sub_div] at h2
    rw [mul_comm (n : ℝ), ← div_le_iff₀ (Nat.cast_pos.mpr hn), neg_div]
    linarith only [hh,h1,h2]
  intro u Q' H' h'
  have h1 := (abs_le.mp (gauss_estimate h' hs hL hP hD w hn)).1
  have h2 := score_le Q' L hP w hd
  refine ⟨by linarith only [h1,h2],?_⟩
  rw [sub_div] at hh h2 ⊢
  linarith only [hh,h1,h2]

end
end Erdos366.Prices.Torus
