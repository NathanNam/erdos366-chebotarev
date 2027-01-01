import L211Clear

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

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}
variable {U : Finset (FinPlace K)} {P : Finset Nat.Primes}
variable {m : ℕ} {c : Place K → K}
variable {A : Type} [Field A] [CharZero A] [Fintype X]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A} {i : K →+* A}
variable {s : Finset Plane} {w : ν → ℝ} {d : ν →₀ ℕ}
variable {T : X → MvPolynomial ν K}
variable {p : InfinitePlace K → Present K X ν}
variable {ρ : PairLaws A} {u : FinPlace ℚ} {q : LocalPair A u t}
variable {M r : ℝ}
variable {R : ∀ v : FinPlace ℚ, LocalPair A v t → Family ν A}
variable {S : Finset Nat.Primes}


theorem normalize {x y r e b l : ℝ} (hn : 0 < n) (he : 0 ≤ e)
    (h : l ≤ x / n + 2*e) (hmin : min x (n*r) ≤ y + 2*b) :
    min l r ≤ y/n + (2*e + 2*b/n) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rcases le_total x (n*r) with hu | hu
  · rw [min_eq_left hu] at hmin
    have hx := div_le_div_of_nonneg_right hmin hn'.le
    rw [add_div] at hx
    exact (min_le_left _ _).trans (by linarith only [hx,h])
  rw [min_eq_right hu, mul_comm (n:ℝ) r] at hmin
  have hx := (le_div_iff₀ hn').mpr hmin
  rw [add_div] at hx
  exact (min_le_right _ _).trans (by linarith only [hx,he])

def penalty (K : Type) [Field K] [NumberField K] (s : Finset Plane) (D k n : ℕ) : ℝ :=
  2 * overhead s D k n + 2 * widthCost K s / n

theorem point (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (ht : 0 < t)
    (hq : q ∈ (induced ρ ht u : Measure (LocalPair A u t)).support)
    (hR : IsGauss q.price (R u q))
    (hl : 0 ≤ polyLoss H R L (MvPolynomial.map i ∘ T) w u q)
    (hδ : 0 < δ) (hn : 0 < n) (hM : 0 ≤ M)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hv : ∀ v, valid T t D v (p v))
    (hcon : Control (fun v => (p v).S) D a F)
    (hset : ∀ z : FinPlace K, z.resPrime ∈ S → z ∈ U)
    (hu : ∀ z : FinPlace K, z.resPrime.val ∣ a → z ∈ U)
    (he : request U a M t ≤ E) (hav : Avoids U P)
    (hc : ChoiceAt U P a n m F E δ t c)
    (hres : Result i H J L T w p G s U P a D n m E δ t d c)
    {j : Nat.Primes} (hj : j ∈ group S P a) (hu' : u.resPrime = j) :
    let V := coeff (tpow T n) d
    let Z := cuts i H J L T w p D n d δ
    let W := corrected (infinity K) c V Z
    (if j ∈ S then min (polyLoss H R L (MvPolynomial.map i ∘ T) w u q) M else 0) ≤
      loss G i (L.pow n) W q / n + penalty K s D (Nat.card ν) n := by
  intro V Z W
  obtain ⟨z,hz,hzq⟩ := induced_place q i
  let r := if j ∈ S then M else 0
  have hr : r ≤ M := by unfold r; split <;> simp [hM]
  have htgt := where_group hset hu hj z (hz.trans hu') M
  obtain ⟨hp,hw,_,hne,hgeo,_⟩ := hres
  have hy := cuts_allowed hcon i H J L T w n d δ
  have hb := capped_gap hi hd ht hq hδ hr hcon.1 hcon.2.1 he hu hav hc z htgt hzq
    hs ((L.supp_pow n).trans hL) hy (V := V) (by
      intro y hym
      obtain ⟨v,rfl⟩ := split_inf hym
      exact (hw (p v).S (hv v).1 (hv v).2.1 (p v).formal (p v).u (p v).shift_zero).1)
    hne hgeo
  have hl' : polyLoss H R L (MvPolynomial.map i ∘ T) w u q ≤
      loss G i (L.pow n) V q / n + 2 * overhead s D (Nat.card ν) n :=
    (hp.2.2.2 hR).2
  have hx := normalize hn ((abs_nonneg _).trans hp.2.1) hl' hb
  by_cases hj' : j ∈ S
  · simpa only [r,hj',↓reduceIte,penalty] using hx
  simpa only [r,hj',↓reduceIte,min_eq_right hl,penalty] using hx


end
end Erdos366.Prices.LocalCost
