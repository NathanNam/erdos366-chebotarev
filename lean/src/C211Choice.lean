import C211Discard
import C211Survive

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

theorem degree_map (i : K →+* A) {P : X → MvPolynomial ν K}
    (hD : ∀ x, (P x).totalDegree ≤ D) :
    ∀ x, ((MvPolynomial.map i ∘ P) x).totalDegree ≤ D := by
  intro x
  rw [Function.comp_apply, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective _ i.injective]
  exact hD x

theorem map_correction (i : K →+* A) (S : X → MvPolynomial (Option ν) K)
    (n : ℕ) (d : ν →₀ ℕ) (B : Finset ℕ) :
    i ∘ correction S n d B = correction (MvPolynomial.map i ∘ S) n d B := by
  funext x
  simp only [correction, map_coeff_power, Function.comp_apply, Finset.sum_apply, map_sum]

theorem embed_ne {Y : Type} (i : K →+* A) {V : Y → K} (hV : V ≠ 0) :
    i ∘ V ≠ 0 := by
  intro h
  apply hV
  funext x
  exact i.injective ((congrFun h x).trans (map_zero i).symm)

variable [Finite ν] [Fintype X]
variable {P : X → MvPolynomial ν K} {S : X → MvPolynomial (Option ν) K}
variable {i : K →+* A} {formal : I → Bool}

/-- One selection, independent of the place, presentation and states. -/
def Picked (i : K →+* A) (G : Functional circleWidth (trivAV A)) (H : Family ν A)
    (L : Layout Plane X) (P : X → MvPolynomial ν K) (w : ν → ℝ)
    (s : Finset Plane) (D n : ℕ) (d : ν →₀ ℕ) : Prop :=
  let U := MvPolynomial.map i ∘ P
  let V := coeff (tpow P n) d
  let Q := planar G (trivAV_ultra A)
  let C := polyValue H L U w
  let E := overhead s D (Nat.card ν) n
  V ≠ 0 ∧ |C - (Q.real (L.pow n) (i ∘ V) - wt d w) / n| ≤ E ∧
  (∀ r : ν → ℝ, -(wt d r) ≤ n * (polyValue H L U (w+r) - C + 2 * E)) ∧
  ∀ {v : AbsoluteValue A ℝ} {R : PlanePrice v} {F : Family ν A}, IsGauss R F →
    (R.real (L.pow n) (i ∘ V) - wt d w) / n ≤ polyValue F L U w + E ∧
    C - polyValue F L U w ≤
      (Q.real (L.pow n) (i ∘ V) - R.real (L.pow n) (i ∘ V)) / n + 2 * E

theorem choose (i : K →+* A) (h : IsGauss (planar G (trivAV_ultra A)) H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hP : P ≠ 0)
    (hD : ∀ x, (P x).totalDegree ≤ D) (w : ν → ℝ) (hn : 0 < n) :
    ∃ d, Picked i G H L P w s D n d := by
  obtain ⟨d,hv,ha,hb,hc⟩ := Torus.select h hs hL
    (map_ne_zero i i.injective hP) (degree_map i hD) w hn
  rw [map_coeff_power] at hv ha hc
  refine ⟨d,?_,ha,hb,hc⟩
  intro e
  apply hv
  funext x
  simp [e]


end
end Erdos366.Prices.Cut
