import G59Pair

namespace Erdos366.ConeBridge
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost Erdos366.Prices.Cut NumberField
local notation "Qbar" => AlgebraicClosure ℚ

open MeasureTheory
open scoped RealInnerProductSpace

variable {ν : Type} [Finite ν] {t : ℝ} {ht : 0 < t}
variable {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
variable {H : Family ν Qbar} {J : Family (Option ν) Qbar}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}

/-- Use any common prime laws and Gauss families with the stated base
properties. All ordinary cuts, type selection and limits are proved. -/
theorem along_of_laws (hm : Marginals ρ) (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hb : Budget G ρ) (hH : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (hJ : IsGauss (planar G (trivAV_ultra Qbar)) J)
    (hR : ∀ v q, IsGauss q.price (R v q)) : Rear.Along H J ρ ht R := by
  have hc : OneCut H J ρ ht R := one_cut hi hd hb ht hR hH (assemble (one_variable hH hJ))
  have hf : Fixed H J ρ ht R := fixed hm hi hd hb ht hH hR hc
  intro K D X I _ _ _ _ _ _ Z _ _ S i L w hs hint b g p hS hu a B ha f c hlim hcost
  exact Rear.comparison hm hi hd hb hH hR hf i L w hs hint b g p hS hu a B ha f c hlim hcost

/-- Spectral 5.9 with preselected laws, at an arbitrary positive scale. -/
theorem of_laws (hm : Marginals ρ) (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hb : Budget G ρ) (hH : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (hJ : IsGauss (planar G (trivAV_ultra Qbar)) J)
    (hR : ∀ v q, IsGauss q.price (R v q))
    {K I X : Type} [Field K] [NumberField K] [Fintype I] [Fintype X]
    {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    {S : (∀ i, Z i) → X → MvPolynomial ν K}
    (i : K →+* Qbar) (L : Layout Plane X) (w : ν → ℝ)
    (hn : ∀ d, S d ≠ 0) (hint : ∀ d x j, IsIntegral ℤ ((S d x).coeff j))
    (C : I → ProperCone ℝ Plane) {e : Plane} (he : e ≠ 0)
    (hv : ∀ j, ∀ z ∈ C j, ‖z‖ = 1 → 0 ≤ ⟪z, e⟫)
    (p : InfinitePlace K → Presentation K Z X ν)
    (hS : ∀ v, atOne (p v).S = Function.uncurry S)
    (htap : CommonTaps S p) (hu : ∀ v, ExactBudget t v (p v)) :
    SelectedBound i ρ ht (conePrice i H L S w (boundary C))
      (localPrice i R L S w (boundary C))
      (LocalCost.mean fun v => stateCost i H J L S w (boundary C) t (p v)) :=
  apply_along hm (along_of_laws hm hi hd hb hH hJ hR) i L w hn hint C he hv p hS htap hu

/-- Spectral 5.9 at all finite sets of places of all number fields,
for one common system of geometric and local prices. -/
theorem lemma_5_9 :
    ∃ (G : Functional circleWidth (trivAV Qbar)) (ρ : PairLaws Qbar),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule Qbar ∧
      Laws.Dominates G ρ ∧ Budget G ρ ∧
      ∀ (ν : Type) [Finite ν], ∃ (H : Family ν Qbar) (J : Family (Option ν) Qbar),
        IsGauss (planar G (trivAV_ultra Qbar)) H ∧
        IsGauss (planar G (trivAV_ultra Qbar)) J ∧
        ∀ (t : ℝ) (ht : 0 < t), ∃ R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar,
          (∀ v q, IsGauss q.price (R v q)) ∧
          ∀ {K I X : Type} [Field K] [NumberField K] [Fintype I] [Fintype X]
            {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
            {S : (∀ i, Z i) → X → MvPolynomial ν K}
            (i : K →+* Qbar) (L : Layout Plane X) (w : ν → ℝ)
            (_hn : ∀ d, S d ≠ 0) (_hint : ∀ d x j, IsIntegral ℤ ((S d x).coeff j))
            (C : I → ProperCone ℝ Plane) {e : Plane} (_he : e ≠ 0)
            (_hv : ∀ j, ∀ z ∈ C j, ‖z‖ = 1 → 0 ≤ ⟪z, e⟫)
            (p : InfinitePlace K → Presentation K Z X ν)
            (_hS : ∀ v, atOne (p v).S = Function.uncurry S)
            (_htap : CommonTaps S p) (_hb : ∀ v, ExactBudget t v (p v)),
            SelectedBound i ρ ht (conePrice i H L S w (boundary C))
              (localPrice i R L S w (boundary C))
              (LocalCost.mean fun v => stateCost i H J L S w (boundary C) t (p v)) := by
  obtain ⟨G,ρ,hg,hm,hi,hr,hd,hb,hall⟩ := cut_realized
  refine ⟨G,ρ,hg,hm,hi,hr,hd,hb,?_⟩
  intro ν _
  obtain ⟨H,J,hH,hJ,_,hl⟩ := hall ν
  refine ⟨H,J,hH,hJ,fun t ht => ?_⟩
  obtain ⟨R,hR,_,_⟩ := hl t ht
  refine ⟨R,hR,?_⟩
  intro K I X _ _ _ _ Z _ _ S i L w hn hint C e he hv p hS htap hu
  exact of_laws hm hi hd hb hH hJ hR i L w hn hint C he hv p hS htap hu

end
end Erdos366.ConeBridge
