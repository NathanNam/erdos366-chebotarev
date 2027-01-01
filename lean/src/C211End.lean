import C211Compare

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

variable [Finite ν]

/-- The power threshold comes before field, layout, price weights and
tensor. The exponent comes before every presentation and embedding. -/
def CutLaw (G : Functional circleWidth (trivAV A))
    (H : Family ν A) (J : Family (Option ν) A) : Prop :=
  ∀ (s : Finset Plane), s.Nonempty → ∀ (D : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
    ∀ {K X : Type} [Field K] [Fintype X] (i : K →+* A)
      (L : Layout Plane X), L.supp ⊆ s →
    ∀ (P : X → MvPolynomial ν K), P ≠ 0 → (∀ x, (P x).totalDegree ≤ D) →
    ∀ w : ν → ℝ, ∃ d, Picked i G H L P w s D n d ∧ Works i G H J L P w D n d δ

theorem one_variable (h : IsGauss (planar G (trivAV_ultra A)) H)
    (hj : IsGauss (planar G (trivAV_ultra A)) J) :
    CutLaw G H J := by
  intro s hs D δ hδ
  filter_upwards [eventually_margin s D (Nat.card ν) (half_pos hδ)] with n hn
  obtain ⟨hn,he,hg⟩ := hn
  refine ⟨hn, ?_⟩
  intro K X _ _ i L hL P hP hD w
  obtain ⟨d,hd⟩ := choose i h hs hL hP hD w hn
  exact ⟨d,hd,compare_one hj hs hL hn hd hP hδ (he.trans (half_lt_self hδ)) hg⟩

local notation "Qbar" => AlgebraicClosure ℚ

/-- The single-auxiliary-variable estimate uses exactly the same laws
and original Gauss family as the already proved torus comparison. -/
theorem cut_realized :
    ∃ (G : Functional circleWidth (trivAV Qbar)) (ρ : PairLaws Qbar),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule Qbar ∧
      Laws.Dominates G ρ ∧ Budget G ρ ∧
      ∀ (ν : Type) [Finite ν], ∃ (H : Family ν Qbar) (J : Family (Option ν) Qbar),
        IsGauss (planar G (trivAV_ultra Qbar)) H ∧
        IsGauss (planar G (trivAV_ultra Qbar)) J ∧ CutLaw G H J ∧
        ∀ (t : ℝ) (ht : 0 < t), ∃ F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar,
          (∀ v q, IsGauss q.price (F v q)) ∧ UnitLaw H ρ ht F ∧ ShiftLaw H ρ ht F := by
  obtain ⟨G,ρ,hg,hm,hi,hr,hd,hb,hall⟩ := unit_realized
  refine ⟨G,ρ,hg,hm,hi,hr,hd,hb,?_⟩
  intro ν _
  obtain ⟨H,h,hl⟩ := hall ν
  obtain ⟨J,hj,_⟩ := hall (Option ν)
  exact ⟨H,J,h,hj,one_variable h hj,hl⟩


end
end Erdos366.Prices.Cut
