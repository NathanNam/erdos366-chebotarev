import SK209Price
import SK209One
import SK209Field
import SK209Norm
import SK209RMem
import SK209Transfer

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
open scoped BigOperators

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  {ν X J : Type} [Finite ν] [Fintype X] [Fintype J] [Nonempty J]
set_option maxHeartbeats 9200000
set_option maxRecDepth 10000

/-- Two states with a common phase average at all infinite places.
The extra variable is never rotated. The finite places and their
weights are those of K, even when the coefficients lie in F. -/
theorem phasedRaw209 (D : PairData181) (i : K →+* F) (e : F →+* Qbar)
    (χ : J → ν → F) (hχ : ∀ j, phases209 (χ j))
    (L : Layout Plane X)
    (S : X → MvPolynomial ν F) (hn : S ≠ 0) (hi : ∀ x, S x ∈ intPoly ν F)
    (T : InfinitePlace F → X → MvPolynomial (Option ν) F)
    (he : ∀ v, atOne (T v) = S)
    {κ b ε : ℝ} (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε)
    (w f : ν → ℝ) (s : InfinitePlace F → ν → ℝ) (M H : InfinitePlace F → ℝ)
    (harch : ∀ (v : InfinitePlace F) (z : Option ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
      ∏ j, Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding
        (fun o => v.embedding (lift209 (χ j) o) * z o) (T v x)‖ ^ 2) ≤
        Real.exp (Fintype.card J * H v))
    (V : Finset (FinPlace K)) :
    let P := system196 D i e
    let C := P.cold.price.real L (P.arena.eval w ∘ S)
    (∑ v ∈ V, v.place.weight *
      (C - P.mean v (κ/b) (fun y =>
        (P.lab y).price.real L (P.arena.eval w ∘ S)))) ≤
      ∑ v : InfinitePlace F, (Place.inf v).weight *
        ((κ/b) * H v + (P.cold.price.real L
          (P.arena.eval (pad w + fun o => (κ/b) * o.elim (-M v) (s v)) ∘
            T v) - C) +
         (κ/ε) * (P.cold.price.real L
           (P.arena.eval (w + (-ε) • f) ∘ S) - C)) := by
  let P := system196 D i e
  have hp : Gauss.Core P := core196 D i e
  let Y := Layout.pi (fun _ : J => L)
  let U := tpi fun j => spin209 (χ j) ∘ S
  let Z := fun v => tpi fun j => spin209 (lift209 (χ j)) ∘ T v
  let q := fun v => pad w + fun o : Option ν => (κ/b) * o.elim (-M v) (s v)
  have hu (x) : U x ∈ intPoly ν F :=
    (intPoly ν F).prod_mem (fun j _ => spinMem209 (hχ j) (hi (x j)))
  have ht (v) : T v ≠ 0 := atOne_ne (by rw [he v]; exact hn)
  have ha (v : InfinitePlace F) (z : Option ν → ℂ)
      (hz : ∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) :
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding z (Z v x)‖ ^ 2) ≤
        Real.exp (Fintype.card J * H v) := by
    unfold Z
    rw [squareNorm209]
    simpa only [Function.comp_apply,evSpin209] using harch v z hz
  have hh := fieldRaw209 D i e Y U (tensorNe209 χ hχ S hn)
    (fun x => intPoly_coeff (hu x)) Z (fun v => one209 χ S (T v) (he v))
    hk hb hε w f s M (fun v => Fintype.card J * H v) ha V
  let g (p : PriceAt P.B) := p.price.real Y (P.arena.eval w ∘ U)
  let a (p : PriceAt P.B) := p.price.real L (P.arena.eval w ∘ S)
  have hg {p : PriceAt P.B} (h : Good P.arena p) : g p = Fintype.card J * a p :=
    priceCopies209 χ hχ h L w S hn
  refine transfer209 P V (div_nonneg hk.le hε.le) (show 0 < (Fintype.card J:ℝ) by positivity)
    g a (a P.cold) H (fun v => P.cold.price.real Y (P.arena.eval (q v) ∘ Z v))
    (fun v => P.cold.price.real L (P.arena.eval (q v) ∘ T v))
    (P.cold.price.real Y (P.arena.eval (w + (-ε) • f) ∘ U))
    (P.cold.price.real L (P.arena.eval (w + (-ε) • f) ∘ S))
    (fun v => hp.bdd_real Y _ v _) (fun v => hp.bdd_real L _ v _) ?_ ?_ ?_ hh
  · intro v y
    rw [hg (hp.good y),hg hp.cold_good,mul_sub]
  · intro v
    rw [hg hp.cold_good,mul_sub,priceCopies209 (fun j => lift209 (χ j))
      (fun j => phasesLift209 (hχ j)) hp.cold_good L (q v) (T v) (ht v)]
  · rw [hg hp.cold_good,mul_sub,priceCopies209 χ hχ hp.cold_good L _ S hn]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phasedRaw209
