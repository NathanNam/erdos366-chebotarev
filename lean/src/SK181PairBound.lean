import SK181PairArena
import SK181PairPoly

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ
variable {K B : Type} [Field K] [NumberField K] [Field B]
  {a : Arena Qbar B} {H : ColdPrice Qbar} {ρ : PrimeLaws H} {t : ℝ}
  {i : K →+* Qbar} {u : FinPlace ℚ}

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
variable {ν X : Type} [Finite ν] [Fintype X]

/-- Cost of a polynomial tensor in the single selected cold arena. -/
def coldRead181 (D : PairData181) (i : K →+* Qbar) (L : Layout Plane X)
    (T : X → MvPolynomial ν K) (w : ν → ℝ) : ℝ :=
  D.r.lab.price.real L (D.r.arena.eval w ∘ MvPolynomial.map i ∘ T)

/-- Finite-layout comparison for simultaneous formal and specialized
states. Only the original tensor must be integral. No trial or unit
condition on the deformed tensor occurs in this statement. -/
theorem pairBound181 (D : PairData181) (ht : 0 < t) (i : K →+* Qbar)
    (L : Layout Plane X) (T : X → MvPolynomial ν K)
    (hn : T ≠ 0) (hi : ∀ x d, IsIntegral ℤ ((T x).coeff d))
    (w : ν → ℝ) (p : InfinitePlace K → Present K X ν)
    (hp : ∀ v, admissible T t v (p v))
    (U : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)) :
    let C := coldRead181 D i L T w
    (∑ u ∈ U, ∑ z ∈ V u, z.val.place.weight *
      (C - (D.warm i u z ht).mean (fun s =>
        ((D.warm i u z ht).box.lab s).price.real L (D.r.arena.eval w ∘ MvPolynomial.map i ∘ T)))) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight * (t * (p v).M + ∑ j, (p v).mass j *
        ((if (p v).formal j then coldRead181 D i L (p v).S (pad w + (p v).u j)
          else coldRead181 D i L T (w + (p v).u j ∘ some)) - C)) := by
  let F := buildFamily D.r ν
  let J := buildFamily D.r (Option ν)
  have hF : IsGauss (planar (fromLibrary D.cold.toPrice) (trivAV_ultra Qbar)) F :=
    isGauss_build D.r ν
  have hJ : IsGauss (planar (fromLibrary D.cold.toPrice) (trivAV_ultra Qbar)) J :=
    isGauss_build D.r (Option ν)
  choose R hR _ using fun u : FinPlace ℚ => measurable_local ν u t ht
  have hc : OneCut F J (liftLaws D.law) ht R :=
    one_cut D.image D.dom D.budget ht hR hF (Other.assemble (one_variable hF hJ))
  let W := MvPolynomial.map i ∘ T
  let f := Torus.polyLoss F R L W w
  let B := ∑ v : InfinitePlace K, (Place.inf v).weight * Other.amount i F J L T w (p v) t
  obtain ⟨hf,hnn,hs,hl,_⟩ := hc i L T hn hi w p hp
  have hcon : Rear.Conclusion i (liftLaws D.law) ht f B :=
    Rear.conclude D.marg i f hf hnn fun A =>
      (hs.sum_le_tsum A (fun u _ => integral_nonneg_of_ae (hnn u))).trans hl
  have hbound := ConeBridge.selected_bound (H := Torus.polyValue F L W w)
    (P := fun u q => Torus.polyValue (R u q) L W w) D.marg hcon U V
  have hv {α : Type} [Finite α] (S : X → MvPolynomial α K) (x : α → ℝ) :
      coldRead181 D i L S x = Torus.polyValue (buildFamily D.r α) L (MvPolynomial.map i ∘ S) x :=
    pairValue181 D.r (isGauss_build D.r α) L (MvPolynomial.map i ∘ S) x
  dsimp only
  simp only [hv]
  refine le_trans (le_of_eq ?_) hbound
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
  exact congrArg (fun x => z.val.place.weight * (Torus.polyValue F L W w - x))
    (pairRead181 (D.warm i u z ht) (hR u) L W w)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coldRead181
#print axioms Erdos366.Skeleton.Neutral.pairBound181
