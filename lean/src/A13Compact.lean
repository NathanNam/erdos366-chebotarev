import A13ArchValue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
import Mathlib.Analysis.Complex.IsIntegral

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} {i : K →+* A} {t : ℝ} {v : FinPlace K}

open IntermediateField

variable [CharZero A] [Algebra.IsAlgebraic ℚ A] {J : Type*}

/-- Each element of A lies in a fixed number field, where only finitely many
distinct restrictions of the valuation occur. -/
theorem sample_stable (u : Ultrafilter J) (p : J → H.Sample i t v) (x : A) :
    ∃ b : ℝ, ∀ᶠ j in u, (p j).av x = b := by
  let E := IntermediateField.adjoin ℚ ({x} : Set A)
  have : FiniteDimensional ℚ E :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  let : NumberField E := .mk
  let y : E := ⟨x,subset_adjoin _ _ (by simp)⟩
  have h : ∀ᶠ j in u, ∃ w : PPlace E v.resPrime.val, (p j).av x = w.val.abv y ^ t := by
    refine Eventually.of_forall fun j => ?_
    obtain ⟨w,hw⟩ := sample_restrict (p j) E.val.toRingHom
    exact ⟨w,hw y⟩
  obtain ⟨w, hw⟩ := frequently_exists.mp h.frequently
  exact ⟨_,Ultrafilter.frequently_iff_eventually.mp hw⟩

/-- Along any ultrafilter the sample converges, with absolute values
eventually exact on each coefficient and simultaneous convergence on all
placed tensors. -/
theorem sample_limit_full (u : Ultrafilter J) (p : J → H.Sample i t v) :
    ∃ q : H.Sample i t v, (∀ x : A, ∀ᶠ j in u, (p j).av x = q.av x) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
        Tendsto (fun j => (p j).price.real L T) u (𝓝 (q.price.real L T)) := by
  have m : Price.Model (I := J) (F := fun _ => A) (u : Filter J) (fun _ => id) :=
    ⟨Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl,
      fun _ _ => Eventually.of_forall fun _ => rfl,fun _ _ => Eventually.of_forall fun _ => rfl⟩
  obtain ⟨av,tr⟩ := m.track_of_stable (w := fun j => (p j).av) (sample_stable u p)
  obtain ⟨Q,hQ⟩ := m.price_limit tr (fun j => (p j).price)
  refine ⟨⟨av,Q,?_,?_⟩,tr,?_⟩
  · intro x
    obtain ⟨j,hj⟩ := (tr (i x)).exists
    exact hj.symm.trans ((p j).av_map x)
  · intro X _ L T hT
    refine le_of_tendsto (hQ L T) ?_
    filter_upwards [tr.all T] with j hj
    exact (p j).upper L (fun x => (hj x).le.trans (hT x))
  · intro X _ L T
    exact hQ.real m L T

theorem sample_limit (u : Ultrafilter J) (p : J → H.Sample i t v) :
    ∃ q : H.Sample i t v, ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
      Tendsto (fun j => (p j).price.real L T) u (𝓝 (q.price.real L T)) := by
  obtain ⟨q,_,hq⟩ := sample_limit_full u p
  exact ⟨q,hq⟩

end
end Erdos366.Prices.Laws
