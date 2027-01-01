import SK196System
import SK196Constant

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


open NumberField
open scoped BigOperators
variable {K A : Type} [Field K] [NumberField K] [Field A]

theorem core196 (D : PairData181) (i : K →+* A) (e : A →+* Qbar) :
    Gauss.Core (system196 D i e) := by
  refine ⟨good196 e D.r.good, fun {v t} s =>
    good196 e ((box196 D (e.comp i) v t).box.good s), ?_, ?_, ?_, ?_⟩
  · intro v t s X _ L T hT
    have h' (x : X) : IsIntegral ℤ ((e ∘ T) x) :=
      (isIntegral_algHom_iff e.toIntAlgHom e.injective (x := T x)).2 (hT x)
    exact ((box196 D (e.comp i) v t).box.upper s L h').trans (D.r.const L (e ∘ T)).ge
  · intro X _ L T _ g hg
    change (D.r.lab.scale hg).price.real L (D.r.arena.emb ∘ (e ∘ T)) =
      D.r.lab.price.real L (D.r.arena.emb ∘ (e ∘ T))
    rw [PriceAt.scale_real,D.r.const,D.r.const]
    rcases eq_or_ne (e ∘ T) 0 with hz | hn
    · rw [hz]
      simp
    have h := D.cold.hom L (e ∘ T) hg
    rw [D.cold.val_eq_real _ hn,D.cold.val_eq_real _ hn,scaleBot_coe,WithBot.coe_eq_coe] at h
    rw [h, inv_mul_cancel_left₀ hg.ne']
  · intro v t
    let b := box196 D (e.comp i) v t
    exact ⟨b.box.top,b.box.compact,b.regular,b.box.continuous_price⟩
  · intro X _ L T hn hi M ha V t ht
    have hn' : e ∘ T ≠ 0 := by
      intro h
      apply hn
      funext x
      apply e.injective
      exact (congrFun h x).trans (map_zero e).symm
    have hi' (x : X) : IsIntegral ℤ ((e ∘ T) x) :=
      (isIntegral_algHom_iff e.toIntAlgHom e.injective (x := T x)).2 (hi x)
    let f := fun (u : FinPlace ℚ) (z : PPlace K u.resPrime.val) =>
      z.val.place.weight * (D.warm (e.comp i) u z (safePos196 t)).mean (fun s =>
        D.r.lab.price.real L (D.r.arena.emb ∘ (e ∘ T)) -
        ((D.warm (e.comp i) u z (safePos196 t)).box.lab s).price.real L
          (D.r.arena.emb ∘ (e ∘ T)))
    change ∑ v ∈ V, f (base196 v) (point196 v) ≤ t * 𝔼 σ, M σ
    rw [sum196]
    exact (constant196 D (e.comp i) L hn' hi' (arch196 e ha) (V.image base196)
      (fun u => Finset.univ.filter (fun z : PPlace K u.resPrime.val => z.val ∈ V))
      (safePos196 t)).trans_eq (congrArg (fun z : ℝ => z * 𝔼 σ, M σ) (ite_eq_left ht))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.core196
