import SK181PairBound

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

variable {I : Type} [Fintype I] {Z : I → Type} [∀ j, Fintype (Z j)]

/-- The two literal states of G59Pair on common selected conditional
means. The second cold reading uses the original tensor at D = 1.
Here the norm bound is the full finite tensor bound. -/
theorem pairStates181 (D : PairData181) (i : K →+* Qbar)
    (L : Layout Plane ((∀ j, Z j) × X))
    (S : ((∀ j, Z j) × X) → MvPolynomial ν K) (hn : S ≠ 0)
    (hi : ∀ x d, IsIntegral ℤ ((S x).coeff d))
    (T : InfinitePlace K → ((∀ j, Z j) × X) → MvPolynomial (Option ν) K)
    (he : ∀ v, atOne (T v) = S)
    {κ b ε : ℝ} (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε)
    (w f : ν → ℝ) (s : InfinitePlace K → ν → ℝ) (M A : InfinitePlace K → ℝ)
    (harch : ∀ (v : InfinitePlace K) (z : Option ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding z (T v x)‖ ^ 2) ≤ Real.exp (A v))
    (U : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)) :
    let C := coldRead181 D i L S w
    (∑ u ∈ U, ∑ z ∈ V u, z.val.place.weight *
      (C - (D.warm i u z (div_pos hk hb)).mean (fun y =>
        ((D.warm i u z (div_pos hk hb)).box.lab y).price.real L
          (D.r.arena.eval w ∘ MvPolynomial.map i ∘ S)))) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        ((κ/b) * A v + (coldRead181 D i L (T v)
          (pad w + fun o => (κ/b) * o.elim (-M v) (s v)) - C) +
         (κ/ε) * (coldRead181 D i L S (w + (-ε) • f) - C)) := by
  let p (v : InfinitePlace K) := ConeBridge.pair (T v) κ b ε (M v) (A v) hk hε (s v) f
  have ha (v : InfinitePlace K) : admissible S (κ/b) v (p v) := by
    refine ⟨he v,fun z hz => harch v z ?_⟩
    have h : (κ/b)⁻¹ • ∑ j, (p v).mass j • (p v).u j =
        fun o : Option ν => o.elim (-M v) (fun j => s v j - b*f j) :=
      ConeBridge.pair_radii (M := M v) (B := A v) (T v) hk hb hε (s v) f
    rw [h] at hz
    exact hz
  refine le_trans (pairBound181 D (div_pos hk hb) i L S hn hi w p ha U V) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [p,ConeBridge.pair]
  erw [Fintype.sum_bool]
  simp only [id_eq,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [← add_assoc]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairStates181
