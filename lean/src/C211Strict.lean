import C211Choice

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

theorem low_price (hJ : IsGauss (planar G (trivAV_ultra A)) J)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hn : 0 < n)
    (hp : Picked i G H L P w s D n d) (hP : P ≠ 0)
    (hS : atOne S = P) (hD : ∀ x, (S x).totalDegree ≤ D)
    (he : 2 * overhead s D (Nat.card ν) n < δ)
    (hu : ∀ j, formal j = false → u j none = 0) :
    let C := polyValue H L (MvPolynomial.map i ∘ P) w
    let c := prices H J L (MvPolynomial.map i ∘ P) (MvPolynomial.map i ∘ S) w formal u
    let R := correction S n d (removed d n D C δ c u)
    R ≠ 0 → (planar G (trivAV_ultra A)).real (L.pow n) (i ∘ R) ≤
      wt d w + n * (C - δ + overhead s D (Nat.card ν + 1) n)
        + circleWidth s * Real.log ((n * D + 1 : ℕ) : ℝ) := by
  dsimp only
  intro hne
  have hne' := embed_ne i hne
  rw [map_correction] at hne' ⊢
  have hs' := map_ne_zero i i.injective (atOne_ne (hS ▸ hP : atOne S ≠ 0))
  exact discard_sum hJ hs hL hn hs' (degree_map i hD) he hp.2.2.1 hu hne'

/-- The factor one half is a reserve for subsequent summation.
It is obtained for every positive cut margin at sufficiently high powers. -/
theorem strict_price (hJ : IsGauss (planar G (trivAV_ultra A)) J)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hn : 0 < n)
    (hp : Picked i G H L P w s D n d) (hP : P ≠ 0)
    (hS : atOne S = P) (hD : ∀ x, (S x).totalDegree ≤ D)
    (he : 2 * overhead s D (Nat.card ν) n < δ)
    (hu : ∀ j, formal j = false → u j none = 0)
    (hg : n * (overhead s D (Nat.card ν) n + overhead s D (Nat.card ν + 1) n)
      + circleWidth s * Real.log ((n * D + 1 : ℕ) : ℝ) < n * (δ / 2)) :
    let C := polyValue H L (MvPolynomial.map i ∘ P) w
    let c := prices H J L (MvPolynomial.map i ∘ P) (MvPolynomial.map i ∘ S) w formal u
    let V := coeff (tpow P n) d
    let R := correction S n d (removed d n D C δ c u)
    R ≠ 0 → (planar G (trivAV_ultra A)).real (L.pow n) (i ∘ R) + n * (δ / 2) <
      (planar G (trivAV_ultra A)).real (L.pow n) (i ∘ V) := by
  dsimp only
  intro hne
  have hl := low_price hJ hs hL hn hp hP hS hD he hu hne
  have hh := (abs_le.mp hp.2.1).2
  rw [sub_le_comm, le_div_iff₀' (Nat.cast_pos.mpr hn : 0 < (n : ℝ))] at hh
  linarith only [hh,hl,hg]


end
end Erdos366.Prices.Cut
