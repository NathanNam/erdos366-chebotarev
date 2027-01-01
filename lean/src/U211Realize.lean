import U211Window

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
open NumberField
local notation "Qbar" => AlgebraicClosure ℚ

/-- Quantify over all number fields, their realizations in the algebraic
closure, layouts, nonzero integral tensors and all real weight vectors. -/
def UnitLaw {ν : Type} (H : Family ν Qbar) (ρ : PairLaws Qbar)
    {t : ℝ} (ht : 0 < t) (F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar) : Prop :=
  ∀ {K X : Type} [Field K] [NumberField K] [Fintype X]
    (i : K →+* Qbar) (L : Layout Plane X) {P : X → MvPolynomial ν (𝓞 K)}
    (_ : P ≠ 0) (w : ν → ℝ) {M : ℝ}
    (_ : ∀ (σ : K →+* ℂ) (z : ν → ℂ), (∀ j, ‖z j‖ = 1) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ (σ.comp (algebraMap (𝓞 K) K)) z (P x)‖ ^ 2) ≤
        Real.exp M),
    LossBound ρ ht (polyLoss H F L (MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) ∘ P) w) M

def ShiftLaw {ν : Type} (H : Family ν Qbar) (ρ : PairLaws Qbar)
    {t : ℝ} (ht : 0 < t) (F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar) : Prop :=
  ∀ {K X : Type} [Field K] [NumberField K] [Fintype X]
    {I : InfinitePlace K → Type} [∀ v, Fintype (I v)]
    (i : K →+* Qbar) (L : Layout Plane X) {P : X → MvPolynomial ν (𝓞 K)}
    (_ : P ≠ 0) (w : ν → ℝ)
    (m : ∀ v, I v → ℝ) (u : ∀ v, I v → ν → ℝ) (_ : ∀ v j, 0 ≤ m v j)
    {M : InfinitePlace K → ℝ}
    (_ : ∀ (v : InfinitePlace K) (z : ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp ((t⁻¹ • ∑ a, m v a • u v a) j)) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ (v.embedding.comp (algebraMap (𝓞 K) K)) z (P x)‖ ^ 2)
        ≤ Real.exp (M v)),
    let U := MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) ∘ P
    let f := polyLoss H F L U w
    (∀ p, Integrable (f p) (induced ρ ht p : Measure (LocalPair Qbar p t))) ∧
      Summable (fun p => ∫ q, f p q ∂(induced ρ ht p : Measure (LocalPair Qbar p t))) ∧
      (∑' p, ∫ q, f p q ∂(induced ρ ht p : Measure (LocalPair Qbar p t))) ≤
        ∑ v : InfinitePlace K, (Place.inf v).weight *
          (t * M v + ∑ j, m v j * (polyValue H L U (w + u v j) - polyValue H L U w))

/-- Prices 2.11 (unit conclusion) and Windows B:shift hold for a
single choice of the laws from 1.3 and the families from 2.5. -/
theorem unit_realized :
    ∃ (G : Functional circleWidth (trivAV Qbar)) (ρ : PairLaws Qbar),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule Qbar ∧
      Laws.Dominates G ρ ∧ Budget G ρ ∧
      ∀ (ν : Type) [Finite ν], ∃ H : Family ν Qbar,
        IsGauss (planar G (trivAV_ultra Qbar)) H ∧
        ∀ (t : ℝ) (ht : 0 < t), ∃ F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar,
          (∀ v q, IsGauss q.price (F v q)) ∧ UnitLaw H ρ ht F ∧ ShiftLaw H ρ ht F := by
  obtain ⟨G,ρ,hg,hm,hi,hr,hd,hb⟩ := theorem_1_3
  refine ⟨G,ρ,hg,hm,hi,hr,hd,hb,?_⟩
  intro ν _
  obtain ⟨D,hD,_⟩ := proposition_2_5.{0} ν
  let H := D (.geometric G ρ hi hd hb)
  have h : IsGauss (planar G (trivAV_ultra Qbar)) H := hD (.geometric G ρ hi hd hb)
  refine ⟨H,h,?_⟩
  intro t ht
  let F (v : FinPlace ℚ) (q : LocalPair Qbar v t) := D (.localPrice v t ht q)
  have hF : ∀ v q, IsGauss q.price (F v q) := fun v q => hD (.localPrice v t ht q)
  refine ⟨F,hF,?_,?_⟩
  · intro K X _ _ _ i L P hP w M hf
    exact unit_circles hi hd hb ht h hF i L hP w hf
  · intro K X _ _ _ I _ i L P hP w m u hμ M hf
    exact window_shift hi hd hb ht h hF i L hP w m u hμ hf


end
end Erdos366.Prices.Torus
