import SK196Read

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

/-- Direct finite two-state comparison for an arbitrary tensor index X.
In particular an empirical batch can keep its own layout and its full
norm, without adjoining coordinates or proving an indexing equivalence. -/
theorem pairAny196 (D : PairData181) (i : K →+* A) (e : A →+* Qbar)
    (L : Layout Plane X)
    (S : X → MvPolynomial ν K) (hn : S ≠ 0)
    (hi : ∀ x d, IsIntegral ℤ ((S x).coeff d))
    (T : InfinitePlace K → X → MvPolynomial (Option ν) K)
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
  let p (v : InfinitePlace K) : Present K X ν :=
    { S := T v
      idx := Bool
      formal := id
      u := fun d => if d then fun o => (κ/b) * o.elim (-M v) (s v) else (-ε) • pad f
      mass := fun d => if d then 1 else κ/ε
      M := H v
      shift_zero := by intro d hd; cases d <;> simp_all [pad]
      nonneg := by intro d; cases d <;> simp [div_nonneg hk.le hε.le] }
  have ha (v : InfinitePlace K) : admissible S (κ/b) v (p v) := by
    refine ⟨he v,fun z hz => harch v z ?_⟩
    have hr : (κ/b)⁻¹ • ∑ a, (p v).mass a • (p v).u a =
        fun o : Option ν => o.elim (-M v) (fun l => s v l - b * f l) := by
      dsimp only [p]
      rw [Fintype.sum_bool]
      funext o
      cases o <;> simp [pad] <;> field_simp
      ring
    rw [hr] at hz
    exact hz
  have hp := pairBound181 D h j L S hn hi w p ha
    (V.image base196) (fun u => Finset.univ.filter (fun z : PPlace K u.resPrime.val => z.val ∈ V))
  dsimp only
  simp only [readCold196]
  refine le_trans (le_of_eq ?_) (le_trans (le_of_eq hs) (le_trans hp (le_of_eq ?_)))
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [readWarm196 D i e L S w v h]
    rfl
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [p]
  erw [Fintype.sum_bool]
  simp only [id_eq,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [← add_assoc]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairAny196
