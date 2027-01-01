import R59Pass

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

variable {G : Functional circleWidth (trivAV Qbar)}

theorem vanishing {r b : ℕ → ℝ} {C t E m : ℝ}
    (hr : Tendsto r atTop atTop) (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n => b n + t * spread C (r n) * E + 1/r n * m) atTop (𝓝 c) := by
  have h1 := (spread_limit C).comp hr
  have h2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hr
  simpa [Function.comp_def] using
    (hb.add ((h1.const_mul t).mul_const E)).add (h2.mul_const m)

/-- Along any escaping sequence of record sites, the two ordinary
difference limits suffice. Integrability of the limits is a conclusion. -/
theorem comparison [Finite ν] (hm : Marginals ρ) (hi : ImageLaws ρ)
    (hd : Laws.Dominates G ρ) (hB : Budget G ρ)
    (hH : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (hR : ∀ v q, IsGauss q.price (R v q)) (hfix : Fixed H J ρ ht R)
    (i : K →+* Qbar) (L : Layout Plane X) (w : ν → ℝ) (hs : separated S)
    (hint : ∀ d x j, IsIntegral ℤ ((S d x).coeff j)) (b : Plane)
    (g : D ≃ (∀ i, Z i)) (p : InfinitePlace K → Present K (D × X) ν)
    (hS : ∀ v, atOne (p v).S = Function.uncurry S) (hu : ∀ v, Bounds t v (p v))
    (a : ℕ → Plane) (B : ℕ → I → Finset Plane)
    (ha : Tendsto (fun n => dist (a n) b) atTop atTop)
    (f : Losses t) (c : ℝ)
    (hf : ∀ u, ∀ᵐ q ∂(induced ρ ht u : Measure (LocalPair Qbar u t)),
      Tendsto (fun n => polyLoss H R (arrange (a n) L D Z (B n))
        (MvPolynomial.map i ∘ attach g (B n) S) w u q) atTop (𝓝 (f u q)))
    (hc : Tendsto (fun n => mean (costs i H J (arrange (a n) L D Z (B n))
      (attach g (B n) S) w (fun v => bodyState g (B n) (p v)) t)) atTop (𝓝 c)) :
    Conclusion i ρ ht f c := by
  let uₙ := fun n => polyLoss H R (arrange (a n) L D Z (B n))
    (MvPolynomial.map i ∘ attach g (B n) S) w
  have hreg (n) := regular hi hd hB ht hH hR i (arrange (a n) L D Z (B n))
    (attached_ne g (B n) hs) (integral_attach hint g (B n)) w
  obtain ⟨C,E,_,he⟩ := finite_scale hfix i L w hs hint b g p hS hu
  refine pass hm i uₙ f (fun n => (hreg n).1) (fun n => (hreg n).2) hf ?_
  intro U
  let m := selectedMass U (fun u => (Finset.univ : Finset (PPlace K u.resPrime.val))) +
    mean (mass p)
  refine ⟨_,vanishing (C := C) (E := E) (m := m) (t := t) ha hc,?_⟩
  filter_upwards [ha.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  exact he _ hn (a n) le_rfl (B n) U (fun _ => Finset.univ)

end
end Erdos366.Rear
