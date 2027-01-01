import I25Stable
import I25Model

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

variable {Q : PlanePrice v} (r : Lifted Q) {J : Type} (w : J → ℝ)

theorem model_bound {u : Ultrafilter (Finset J)}
    (hu : (u : Filter (Finset J)) ≤ atTop) {φ : Finset J → RatFunField J A → r.field}
    (hm : Price.Model u φ) (he : ∀ P, ∀ᶠ s in u, φ s (insertPoly P) = finiteEval r w s P)
    (x : RatFunField J A) : ∃ c, ∀ᶠ s in u, r.lab.av (φ s x) ≤ c := by
  obtain ⟨P,D,hD,e⟩ := IsFractionRing.div_surjective (MvPolynomial J A) x
  have hn : D ≠ 0 := nonZeroDivisors.ne_zero hD
  have hd : insertPoly D ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective (MvPolynomial J A) (RatFunField J A))).mpr hn
  have hx : x * insertPoly D = insertPoly P := (eq_div_iff hd).mp e.symm
  refine ⟨gauss v w P / gauss v w D,?_⟩
  filter_upwards [hm.mul x (insertPoly D), he D, he P,
    (stable_abs r w P).filter_mono hu, (stable_abs r w D).filter_mono hu,
    (stable_ne r w D hn).filter_mono hu] with s h hD' hP' h₁ h₂ h₃
  rw [hx,hD',hP'] at h
  rw [← h₁, ← h₂, h, map_mul, mul_div_cancel_right₀ _ (r.lab.av.pos h₃).ne']

/-- Agreement on all finite subfamilies, with no countability restriction on J. -/
structure Compatible {J : Type} {Q : PlanePrice v} (r : Lifted Q) (w : J → ℝ) where
  av : AbsoluteValue (RatFunField J A) ℝ
  price : PlanePrice av
  absolute (P : MvPolynomial J A) : av (insertPoly P) = gauss v w P
  finite {ν X : Type} [Finite ν] [Finite X] (f : ν ↪ J)
      (L : Layout Plane X) (T : X → MvPolynomial ν A) :
    price.real L (insertPoly ∘ (MvPolynomial.rename f ∘ T)) =
      (extension r (w ∘ f)).real L (insertPoly ∘ T)

theorem assemble : Nonempty (Compatible r w) := by
  let u := Ultrafilter.of (atTop : Filter (Finset J))
  have hu : (u : Filter (Finset J)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨φ,hm,he⟩ := field_model (B := RatFunField J A) u (finiteEval r w)
    (fun P hp => (stable_ne r w P hp).filter_mono hu)
  obtain ⟨b,R,hb,hR⟩ := price_limit (w := fun _ => r.lab.av) hm
    (model_bound r w hu hm he) (fun _ => r.lab.price)
  refine ⟨⟨b,R,?_,?_⟩⟩
  · intro P
    refine tendsto_nhds_unique_of_eventuallyEq (hb (insertPoly P)) tendsto_const_nhds ?_
    filter_upwards [he P,(stable_abs r w P).filter_mono hu] with s he' ha
    exact (congrArg r.lab.av he').trans ha
  · intro ν X _ _ f L T
    let P := MvPolynomial.rename f ∘ T
    refine tendsto_nhds_unique_of_eventuallyEq (hR.real hm L (insertPoly ∘ P)) tendsto_const_nhds ?_
    filter_upwards [eventually_all.mpr (fun x => he (P x)),
      (stable_value r w f L T).filter_mono hu] with s hs ht
    exact (congrArg (r.lab.price.real L)
      (show φ s ∘ (insertPoly ∘ P) = finiteEval r w s ∘ P from funext hs)).trans ht

end
end Erdos366.Prices.Interp
