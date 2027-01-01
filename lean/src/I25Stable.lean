import I25Converge
import I25Rename
import I25Project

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

/-- Evaluation on a finite set of indeterminates with the prescribed weights. -/
def finiteEval (r : Lifted Q) (w : J → ℝ) (s : Finset J) :
    MvPolynomial J A →+* r.field :=
  (r.arena.eval (w ∘ (Subtype.val : ↥s → J))).comp (project s)

/-- The scalar Gauss absolute value, including the zero polynomial. -/
def gauss (v : AbsoluteValue A ℝ) (w : J → ℝ) (P : MvPolynomial J A) : ℝ :=
  if h : P = 0 then 0 else
    P.support.sup' (MvPolynomial.support_nonempty.mpr h)
      (fun d => v (P.coeff d) * Real.exp (-(wt d w)))

theorem renamed_abs (f : ν ↪ J) (P : MvPolynomial ν A) :
    gauss v w (MvPolynomial.rename f P) =
      r.lab.av (r.arena.eval (w ∘ f) P) := by
  by_cases hP : P = 0
  · simp [hP,gauss]
  have hn : MvPolynomial.rename f P ≠ 0 := (map_ne_zero_iff _
    (MvPolynomial.rename_injective _ f.injective)).mpr hP
  rw [gauss, dite_eq_right hn, radius_rename v P hP f w hn]
  exact (polynomial_abs r (w ∘ f) P hP).symm.trans (frac_av _ _ _)

theorem stable_abs (P : MvPolynomial J A) :
    ∀ᶠ s : Finset J in atTop, r.lab.av (finiteEval r w s P) = gauss v w P := by
  filter_upwards [eventually_ge_atTop P.vars] with s hs
  let f : ↥s ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
  have hv : ↑P.vars ⊆ Set.range f := fun j hj => ⟨⟨j,hs hj⟩,rfl⟩
  obtain ⟨T,hT⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P _ f.injective hv
  have he : project s P = T := by
    rw [← hT]
    exact MvPolynomial.killCompl_rename_app Subtype.val_injective T
  rw [finiteEval,RingHom.comp_apply, he, ← hT, renamed_abs r w f T]
  rfl

theorem stable_ne (P : MvPolynomial J A) (hp : P ≠ 0) :
    ∀ᶠ s : Finset J in atTop, finiteEval r w s P ≠ 0 := by
  filter_upwards [project_ne P hp] with s hs
  exact (map_ne_zero_iff _ (r.good.inj _)).mpr hs

theorem compare_rename {μ : Type} [Finite μ] (f : ν ↪ μ)
    (z : μ → ℝ) (L : Layout Plane X) (T : X → MvPolynomial ν A) :
    r.lab.price.real L (r.arena.eval z ∘ (MvPolynomial.rename f ∘ T)) =
      r.lab.price.real L (r.arena.eval (z ∘ f) ∘ T) := by
  by_cases ht : T = 0
  · have h (g : MvPolynomial ν A →+* r.field) : g ∘ T = 0 := by
      rw [ht]; exact funext fun _ => map_zero _
    rw [h (r.arena.eval (z ∘ f)), FlexPrice.real_zero]
    exact (congrArg (r.lab.price.real L)
      (h ((r.arena.eval z).comp (MvPolynomial.rename f).toRingHom))).trans (FlexPrice.real_zero _ _)
  have hr : MvPolynomial.rename f ∘ T ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
    exact Function.ne_iff.mpr ⟨x,(map_ne_zero_iff _
      (MvPolynomial.rename_injective _ f.injective)).mpr hx⟩
  rw [← polynomial_value, ← polynomial_value]
  exact tendsto_nhds_unique_of_eventuallyEq (converges r z L _ hr)
    (converges r (z ∘ f) L T ht) (Eventually.of_forall fun n => approx_rename Q L T ht f z n hr)

theorem stable_value (f : ν ↪ J) (L : Layout Plane X) (T : X → MvPolynomial ν A) :
    ∀ᶠ s : Finset J in atTop,
      r.lab.price.real L (finiteEval r w s ∘ (MvPolynomial.rename f ∘ T)) =
      (extension r (w ∘ f)).real L (insertPoly ∘ T) := by
  have he : ∀ᶠ s : Finset J in atTop, ∀ j, f j ∈ s :=
    eventually_all.mpr fun j => (eventually_ge_atTop ({f j} : Finset J)).mono
      (fun _ hs => hs (Finset.mem_singleton_self _))
  filter_upwards [he] with s hs
  let g : ν ↪ ↥s := ⟨fun j => ⟨f j,hs j⟩,fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  rw [polynomial_value]
  refine Eq.trans ?_ (compare_rename r g (w ∘ Subtype.val) L T)
  apply congrArg (r.lab.price.real L)
  exact funext fun x => congrArg (r.arena.eval (w ∘ Subtype.val)) (project_rename f s hs (T x))

end
end Erdos366.Prices.Interp
