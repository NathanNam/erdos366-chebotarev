import E59Places

namespace Erdos366.Empirical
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
open Erdos366.Prices.LocalCost
open Erdos366.Prices

local notation "Qbar" => AlgebraicClosure ℚ
variable {K X D ν : Type} [Field K] 
variable {k : ℕ} {f : X → D} {a : Plane} {L : Layout Plane X} {s : Finset Plane}
variable {T : X → MvPolynomial ν K} {h : D → Fin (k+1)}
variable [Fintype X] {i : K →+* Qbar} {H : Family ν Qbar} {J : Family (Option ν) Qbar}
variable {w : ν → ℝ} {e t : ℝ}
variable [Fintype D] [NumberField K] {p : InfinitePlace K → Present K X ν}
variable {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}


/-- Select the type before the archimedean data and the local events.
At any fixed layout the original price loss is at most the specified error. -/
def Fixed (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (ρ : PairLaws Qbar) (ht : 0 < t)
    (R : ∀ u : FinPlace ℚ, LocalPair Qbar u t → Family ν Qbar) : Prop :=
  ∀ {K X D : Type} [Field K] [NumberField K] [Fintype X] [Fintype D] [Nonempty D]
    (i : K →+* Qbar) (L : Layout Plane X) (T : X → MvPolynomial ν K)
    (w : ν → ℝ) (f : X → D) (a : Plane), L.At a f → T ≠ 0 →
    (∀ x d, IsIntegral ℤ ((T x).coeff d)) →
    ∀ (s : Finset Plane), s.Nonempty → L.supp ⊆ s → ∀ (k : ℕ), 0 < k →
    ∃ h, Best i H L T w f k h (err s (Fintype.card D) k) ∧
    ∀ (p : InfinitePlace K → Present K X ν), (∀ v, atOne (p v).S = T) →
    (∀ v, fibers f k h t v (p v)) →
    ∀ (I : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)),
    wanted i ρ ht (polyLoss H R L (MvPolynomial.map i ∘ T) w) I V ≤
      mean (costs i H J L T w p t) + err s (Fintype.card D) k * (selectedMass I V + mean (mass p))

theorem fixed [Finite ν] (hm : Marginals ρ) (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hB : Budget G ρ) (ht : 0 < t) (hH : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (hR : ∀ v q, IsGauss q.price (R v q)) (hc : OneCut H J ρ ht R) :
    Fixed H J ρ ht R := by
  intro K X D _ _ _ _ _ i L T w f a hf hn hint s hs hL k hk
  obtain ⟨h,hb⟩ := choose_type i H hf hn w hs hL hk
  exact ⟨h,hb,fun p hS htorus I V =>
    places hm hi hd hB ht hH hR hc hf hk hn hb hint hS htorus I V⟩

theorem empirical_realized :
    ∃ (G : Functional circleWidth (trivAV Qbar)) (ρ : PairLaws Qbar),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule Qbar ∧
      Laws.Dominates G ρ ∧ Budget G ρ ∧
      ∀ (ν : Type) [Finite ν], ∃ (H : Family ν Qbar) (J : Family (Option ν) Qbar),
        IsGauss (planar G (trivAV_ultra Qbar)) H ∧
        IsGauss (planar G (trivAV_ultra Qbar)) J ∧
        ∀ (t : ℝ) (ht : 0 < t), ∃ R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar,
          (∀ v q, IsGauss q.price (R v q)) ∧ UnitLaw H ρ ht R ∧ ShiftLaw H ρ ht R ∧
          OneCut H J ρ ht R ∧ Fixed H J ρ ht R := by
  obtain ⟨G,ρ,hg,hm,hi,hr,hd,hb,hall⟩ := newton_realized
  refine ⟨G,ρ,hg,hm,hi,hr,hd,hb,?_⟩
  intro ν _
  obtain ⟨H,J,hH,hJ,_,_,hl⟩ := hall ν
  refine ⟨H,J,hH,hJ,fun t ht => ?_⟩
  obtain ⟨R,hR,hu,hs,hc⟩ := hl t ht
  exact ⟨R,hR,hu,hs,hc,fixed hm hi hd hb ht hH hR hc⟩


end
end Erdos366.Empirical
