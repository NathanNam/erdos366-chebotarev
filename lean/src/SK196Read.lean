import SK196System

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


open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
variable {K A : Type} [Field K] [NumberField K] [Field A]
    {ν X : Type} [Finite ν] [Fintype X]

omit [Fintype X] in
/-- Evaluation on a tensor defined over K commutes with restriction of
the constant field, without changing the ambient values. -/
theorem evalMap196 (D : PairData181) (i : K →+* A) (e : A →+* Qbar)
    (S : X → MvPolynomial ν K) (w : ν → ℝ) :
    (system196 D i e).arena.eval w ∘ MvPolynomial.map i ∘ S =
      D.r.arena.eval w ∘ MvPolynomial.map (e.comp i) ∘ S := by
  funext x
  change (restrict196 D.r.arena e).eval w (MvPolynomial.map i (S x)) = _
  rw [evalRestrict196, RingHom.comp_apply, MvPolynomial.map_map]
  rfl

theorem readCold196 (D : PairData181) (i : K →+* A) (e : A →+* Qbar)
    (L : Layout Plane X) (S : X → MvPolynomial ν K) (w : ν → ℝ) :
    (system196 D i e).cold.price.real L
        ((system196 D i e).arena.eval w ∘ MvPolynomial.map i ∘ S) =
      coldRead181 D (e.comp i) L S w := by
  rw [evalMap196]
  rfl

/-- At positive temperature the conditional means and laboratories in the
Gauss system are exactly those of the two-state comparison. -/
theorem readWarm196 (D : PairData181) (i : K →+* A) (e : A →+* Qbar)
    (L : Layout Plane X) (S : X → MvPolynomial ν K) (w : ν → ℝ)
    (v : FinPlace K) {t : ℝ} (ht : 0 < t) :
    (system196 D i e).mean v t (fun y =>
      ((system196 D i e).lab y).price.real L
        ((system196 D i e).arena.eval w ∘ MvPolynomial.map i ∘ S)) =
      (D.warm (e.comp i) (base196 v) (point196 v) ht).mean (fun y =>
        ((D.warm (e.comp i) (base196 v) (point196 v) ht).box.lab y).price.real L
          (D.r.arena.eval w ∘ MvPolynomial.map (e.comp i) ∘ S)) := by
  rw [evalMap196]
  let g (r : {z : ℝ // 0 < z}) :=
    let B := D.warm (e.comp i) (base196 v) (point196 v) r.property
    B.mean fun y => (B.box.lab y).price.real L
      (D.r.arena.eval w ∘ MvPolynomial.map (e.comp i) ∘ S)
  exact congrArg g (show (⟨safe196 t,safePos196 t⟩ : {z : ℝ // 0 < z}) = ⟨t,ht⟩
    from Subtype.ext (show safe196 t = t from ite_eq_left ht))

variable {I : Type} [Fintype I] {Z : I → Type} [∀ j, Fintype (Z j)]

/-- Two-state comparison on the actual system, indexed directly by the
requested places of K. Only the first tensor is required to be integral. -/
theorem pairStates196 (D : PairData181) (i : K →+* A) (e : A →+* Qbar)
    (L : Layout Plane ((∀ j, Z j) × X))
    (S : ((∀ j, Z j) × X) → MvPolynomial ν K) (hn : S ≠ 0)
    (hi : ∀ x d, IsIntegral ℤ ((S x).coeff d))
    (T : InfinitePlace K → ((∀ j, Z j) × X) → MvPolynomial (Option ν) K)
    (he : ∀ v, atOne (T v) = S)
    {κ b ε : ℝ} (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε)
    (w f : ν → ℝ) (s : InfinitePlace K → ν → ℝ) (M H : InfinitePlace K → ℝ)
    (harch : ∀ (v : InfinitePlace K) (z : Option ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding z (T v x)‖ ^ 2) ≤ Real.exp (H v))
    (V : Finset (FinPlace K)) :
    let P := system196 D i e
    let C := P.cold.price.real L (P.arena.eval w ∘ MvPolynomial.map i ∘ S)
    (∑ v ∈ V, v.place.weight *
      (C - P.mean v (κ/b) (fun y =>
        (P.lab y).price.real L (P.arena.eval w ∘ MvPolynomial.map i ∘ S)))) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        ((κ/b) * H v + (P.cold.price.real L
          (P.arena.eval (pad w + fun o => (κ/b) * o.elim (-M v) (s v)) ∘
            MvPolynomial.map i ∘ T v) - C) +
         (κ/ε) * (P.cold.price.real L
           (P.arena.eval (w + (-ε) • f) ∘ MvPolynomial.map i ∘ S) - C)) := by
  let j := e.comp i
  let h := div_pos hk hb
  let g (u : FinPlace ℚ) (z : PPlace K u.resPrime.val) :=
    z.val.place.weight * (coldRead181 D j L S w -
      (D.warm j u z h).mean (fun y =>
        ((D.warm j u z h).box.lab y).price.real L
          (D.r.arena.eval w ∘ MvPolynomial.map j ∘ S)))
  have hs := sum196 V g
  have hp := pairStates181 D j L S hn hi T he hk hb hε w f s M H harch
    (V.image base196) (fun u => Finset.univ.filter (fun z : PPlace K u.resPrime.val => z.val ∈ V))
  dsimp only
  simp only [readCold196]
  refine le_trans (le_of_eq ?_) (le_trans (le_of_eq hs) hp)
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [readWarm196 D i e L S w v h]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.evalMap196
#print axioms Erdos366.Skeleton.Neutral.readCold196
#print axioms Erdos366.Skeleton.Neutral.readWarm196
#print axioms Erdos366.Skeleton.Neutral.pairStates196
