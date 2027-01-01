import R59Limit

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable {X Y : Type}
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost NumberField
local notation "Qbar" => AlgebraicClosure ℚ

variable {ν : Type} {S : D → X → MvPolynomial ν K} {i : K →+* Qbar}
variable {L : Layout Plane X} {H : Family ν Qbar} {w : ν → ℝ}
variable {e t r C : ℝ}
open Erdos366.Prices.Cut
variable [Fintype I] [Fintype D] [∀ i, Fintype (Z i)] [Fintype X]
open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable [Nonempty D] [∀ i, Nonempty (Z i)] [NumberField K]
variable {J : Family (Option ν) Qbar} {ρ : PairLaws Qbar}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}
variable {ht : 0 < t} {c : ℝ}


/-- A single price family works for every recorded finite body and
every escaping sequence. The two difference limits are explicit. -/
def Along (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (ρ : PairLaws Qbar) (ht : 0 < t)
    (R : ∀ u : FinPlace ℚ, LocalPair Qbar u t → Family ν Qbar) : Prop :=
  ∀ {K D X I : Type} [Field K] [NumberField K] [Fintype D] [Nonempty D]
    [Fintype X] [Fintype I] {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    {S : D → X → MvPolynomial ν K}
    (i : K →+* Qbar) (L : Layout Plane X) (w : ν → ℝ) (_hs : separated S)
    (_hint : ∀ d x j, IsIntegral ℤ ((S d x).coeff j)) (b : Plane)
    (g : D ≃ (∀ i, Z i)) (p : InfinitePlace K → Present K (D × X) ν)
    (_hS : ∀ v, atOne (p v).S = Function.uncurry S) (_hu : ∀ v, Bounds t v (p v))
    (a : ℕ → Plane) (B : ℕ → I → Finset Plane)
    (_ha : Tendsto (fun n => dist (a n) b) atTop atTop)
    (f : Losses t) (c : ℝ)
    (_hf : ∀ u, ∀ᵐ q ∂(induced ρ ht u : Measure (LocalPair Qbar u t)),
      Tendsto (fun n => polyLoss H R (arrange (a n) L D Z (B n))
        (MvPolynomial.map i ∘ attach g (B n) S) w u q) atTop (𝓝 (f u q)))
    (_hc : Tendsto (fun n => mean (costs i H J (arrange (a n) L D Z (B n))
      (attach g (B n) S) w (fun v => bodyState g (B n) (p v)) t)) atTop (𝓝 c)), Conclusion i ρ ht f c

theorem rear_realized :
    ∃ (G : Functional circleWidth (trivAV Qbar)) (ρ : PairLaws Qbar),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule Qbar ∧
      Laws.Dominates G ρ ∧ Budget G ρ ∧
      ∀ (ν : Type) [Finite ν], ∃ (H : Family ν Qbar) (J : Family (Option ν) Qbar),
        IsGauss (planar G (trivAV_ultra Qbar)) H ∧
        IsGauss (planar G (trivAV_ultra Qbar)) J ∧
        ∀ (t : ℝ) (ht : 0 < t), ∃ R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar,
          (∀ v q, IsGauss q.price (R v q)) ∧ Fixed H J ρ ht R ∧ Along H J ρ ht R := by
  obtain ⟨G,ρ,hg,hm,hi,hr,hd,hb,hall⟩ := empirical_realized
  refine ⟨G,ρ,hg,hm,hi,hr,hd,hb,?_⟩
  intro ν _
  obtain ⟨H,J,hH,hJ,hl⟩ := hall ν
  refine ⟨H,J,hH,hJ,fun t ht => ?_⟩
  obtain ⟨R,hR,_,_,_,hf⟩ := hl t ht
  refine ⟨R,hR,hf,?_⟩
  intro K D X I _ _ _ _ _ _ Z _ _ S i L w hs hint b g p hS hu a B ha f c hlim hcost
  exact comparison hm hi hd hb hH hR hf i L w hs hint b g p hS hu a B ha f c hlim hcost

end
end Erdos366.Rear
