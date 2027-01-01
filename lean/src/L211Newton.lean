import L211Select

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

local notation "Qbar" => AlgebraicClosure ℚ
variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}
variable {U : Finset (FinPlace K)} {P : Finset Nat.Primes}
variable {m : ℕ} {c : Place K → K}
variable [Fintype X]
variable {G : Functional circleWidth (trivAV Qbar)} {L : Layout Plane X}
variable {H : Family ν Qbar} {J : Family (Option ν) Qbar} {i : K →+* Qbar}
variable {s : Finset Plane} {w : ν → ℝ} {d : ν →₀ ℕ}
variable {T : X → MvPolynomial ν K}
variable {p : InfinitePlace K → Present K X ν}
variable {ρ : PairLaws Qbar} {u : FinPlace ℚ} {q : LocalPair Qbar u t}
variable {M r : ℝ}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}
variable {S : Finset Nat.Primes}

/-- Prices 2.11 with the exact deformation profile invoked in Spectral
4628–4653. An ordinary tensor, precisely the infinite places deformed,
one added variable specialized at one, the specified radii. -/
def OneCut (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (ρ : PairLaws Qbar) (ht : 0 < t)
    (R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar) : Prop :=
  ∀ {K X : Type} [Field K] [NumberField K] [Fintype X]
    (i : K →+* Qbar) (L : Layout Plane X) (T : X → MvPolynomial ν K),
    T ≠ 0 → (∀ x e, IsIntegral ℤ ((T x).coeff e)) →
    ∀ (w : ν → ℝ) (p : InfinitePlace K → Present K X ν),
      (∀ v, admissible T t v (p v)) →
      let f := polyLoss H R L (MvPolynomial.map i ∘ T) w
      let B := ∑ v : InfinitePlace K, (Place.inf v).weight * Other.amount i H J L T w (p v) t
      (∀ v, Integrable (f v) (induced ρ ht v : Measure (LocalPair Qbar v t))) ∧
      (∀ v, ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair Qbar v t)), 0 ≤ f v q) ∧
      Summable (fun v => ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ∧
      (∑' v, ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ≤ B ∧
      ∀ (I : Finset (FinPlace ℚ)) (E : ∀ v, Set (LocalPair Qbar v t)),
        (∑ v ∈ I, ∫ q in E v, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ≤ B

theorem one_cut [Finite ν] (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hb : Budget G ρ) (ht : 0 < t) (hR : ∀ v q, IsGauss q.price (R v q))
    (hH : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (ha : Assembles G H J) : OneCut H J ρ ht R := by
  intro K X _ _ _ i L T hn hint w p hv
  obtain ⟨D,hD,hv'⟩ := get_degree hv
  obtain ⟨_,hnn⟩ := regular hi hd hb ht hH hR i L hn hint w
  obtain ⟨hf,hs,htot⟩ := total hi hd hb ht hR hH ha hn hint hD hv'
  exact ⟨hf,hnn,hs,htot,fun I E => (select_events ht _ hf hnn hs I E).trans htot⟩

/-- The conclusion uses a single choice of laws and Gauss extensions.
No comparison for deformed tensors is assumed. -/
theorem newton_realized :
    ∃ (G : Functional circleWidth (trivAV Qbar)) (ρ : PairLaws Qbar),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule Qbar ∧
      Laws.Dominates G ρ ∧ Budget G ρ ∧
      ∀ (ν : Type) [Finite ν], ∃ (H : Family ν Qbar) (J : Family (Option ν) Qbar),
        IsGauss (planar G (trivAV_ultra Qbar)) H ∧
        IsGauss (planar G (trivAV_ultra Qbar)) J ∧ CutLaw G H J ∧ Assembles G H J ∧
        ∀ (t : ℝ) (ht : 0 < t), ∃ R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar,
          (∀ v q, IsGauss q.price (R v q)) ∧ UnitLaw H ρ ht R ∧ ShiftLaw H ρ ht R ∧
          OneCut H J ρ ht R := by
  obtain ⟨G,ρ,hg,hm,hi,hr,hd,hb,hall⟩ := assembled_laws
  refine ⟨G,ρ,hg,hm,hi,hr,hd,hb,?_⟩
  intro ν _
  obtain ⟨H,J,hH,hJ,hc,ha,hl⟩ := hall ν
  refine ⟨H,J,hH,hJ,hc,ha,fun t ht => ?_⟩
  obtain ⟨R,hR,hu,hs⟩ := hl t ht
  exact ⟨R,hR,hu,hs,one_cut hi hd hb ht hR hH ha⟩

end
end Erdos366.Prices.LocalCost
