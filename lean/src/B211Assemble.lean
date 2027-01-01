import B211Pass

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


/-- The target set includes the primes of bad reduction before the
accuracy and auxiliary primes are chosen. The auxiliary set stays fixed
as the power tends to infinity. -/
def Assembles (G : Functional circleWidth (trivAV A))
    (H : Family ν A) (J : Family (Option ν) A) : Prop :=
  ∀ {K X : Type} [Field K] [NumberField K] [Fintype X]
    (i : K →+* A) (L : Layout Plane X)
    (s : Finset Plane), s.Nonempty → L.supp ⊆ s →
    ∀ (T : X → MvPolynomial ν K), T ≠ 0 → (∀ x e, IsIntegral ℤ ((T x).coeff e)) →
    ∀ (D : ℕ), (∀ x, (T x).totalDegree ≤ D) →
    ∀ (w : ν → ℝ) (t δ : ℝ), 0 < t → 0 < δ →
    ∀ (p : InfinitePlace K → Present K X ν), (∀ v, valid T t D v (p v)) →
    ∀ W₀ : Finset (FinPlace K),
    ∃ (a : ℕ) (F : ℝ) (U : Finset (FinPlace K)),
      Control (fun v => (p v).S) D a F ∧ W₀ ⊆ U ∧
      (∀ w : FinPlace K, w.resPrime.val ∣ a → w ∈ U) ∧
      ∀ E₀ : ℝ, ∃ (E : ℝ) (P : Finset Nat.Primes), 0 < E ∧ E₀ ≤ E ∧ Avoids U P ∧
        ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ (m : ℕ) (c : Place K → K),
          ChoiceAt U P a n m F E δ t c ∧
          ∃ d : ν →₀ ℕ, Result i H J L T w p G s U P a D n m E δ t d c

theorem assemble (h : CutLaw G H J) : Assembles G H J := by
  intro K X _ _ _ i L s hs hL T hnz hT D hD w t δ ht hδ p hv W₀
  obtain ⟨a,F,hc⟩ := control (fun v => (p v).S) D
  obtain ⟨U,hsub,hU⟩ := enlarge W₀ hc.1
  refine ⟨a,F,U,hc,hsub,hU,fun E₀ => ?_⟩
  obtain ⟨E,hE,he₀,he⟩ := choose_rate (fun v => amount i H J L T w (p v) t) ht E₀
  obtain ⟨P,hP,hg⟩ := glue hU hc.2.1 hE hδ ht
  refine ⟨E,P,hE,he₀,hP,?_⟩
  filter_upwards [h s hs D δ hδ, hg, reserve
    (circleWidth s * Real.log ((infinity K).card + 1 : ℝ)) hδ] with n hn hh hr
  obtain ⟨m,c,hmc⟩ := hh
  obtain ⟨d,hp,hw⟩ := hn.2 i L hL T hnz hD w
  exact ⟨hn.1,m,c,hmc,d,pass hs hL hc hmc hT hp hw hv hr hn.1 ht hδ he⟩

local notation "Qbar" => AlgebraicClosure ℚ

/-- Existence for the actual laws, without a free comparison input. -/
theorem assembled_laws :
    ∃ (G : Functional circleWidth (trivAV Qbar)) (ρ : PairLaws Qbar),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule Qbar ∧
      Laws.Dominates G ρ ∧ Budget G ρ ∧
      ∀ (ν : Type) [Finite ν], ∃ (H : Family ν Qbar) (J : Family (Option ν) Qbar),
        IsGauss (planar G (trivAV_ultra Qbar)) H ∧
        IsGauss (planar G (trivAV_ultra Qbar)) J ∧ CutLaw G H J ∧ Assembles G H J ∧
        ∀ (t : ℝ) (ht : 0 < t), ∃ F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar,
          (∀ v q, IsGauss q.price (F v q)) ∧ UnitLaw H ρ ht F ∧ ShiftLaw H ρ ht F := by
  obtain ⟨G,ρ,hg,hm,hi,hr,hd,hb,hall⟩ := cut_realized
  refine ⟨G,ρ,hg,hm,hi,hr,hd,hb,?_⟩
  intro ν _
  obtain ⟨H,J,hH,hJ,hc,hl⟩ := hall ν
  exact ⟨H,J,hH,hJ,hc,assemble hc,hl⟩


end
end Erdos366.Prices.Other
