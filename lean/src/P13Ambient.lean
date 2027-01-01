import P13Base

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}
variable [CharZero A] {F : Type} [Field F] [NumberField F] {j : F →+* A}
variable {v : FinPlace ℚ}

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

/-- The unrestricted pair space has no geometric price parameter or
domination requirement. Retain the unpowered place at every scale. -/
structure LocalPair (A : Type) [Field A] [CharZero A] (v : FinPlace ℚ) (t : ℝ) where
  place : AbsoluteValue A ℝ
  ultra : IsNonarchimedean place
  over : ∀ x : ℚ, place x = v.abv x
  av : AbsoluteValue A ℝ
  powered : ∀ x, av x = place x ^ t
  price : PlanePrice av

def view (q : LocalPair A v t) : (A → ℝ) × (Raw A Plane → ℝ) :=
  (fun x => q.place x, fun T => q.price.real T.lay T.val)

instance localTopology : TopologicalSpace (LocalPair A v t) :=
  .induced view inferInstance

instance localMeasurable : MeasurableSpace (LocalPair A v t) := borel _
instance localBorel : BorelSpace (LocalPair A v t) := ⟨rfl⟩

theorem view_embedding : IsEmbedding (view (A := A) (v := v) (t := t)) := by
  refine ⟨⟨rfl⟩,?_⟩
  rintro ⟨a,_,_,av,ha,p⟩ ⟨b,_,_,bv,hb,q⟩ h
  have e : a = b := AbsoluteValue.ext fun x => congrFun (congrArg Prod.fst h) x
  subst b
  have he : av = bv := AbsoluteValue.ext fun x => (ha x).trans (hb x).symm
  subst bv
  have hp : ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
      p.val L T = q.val L T := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | ht
    · rw [p.val_zero,q.val_zero]
    rw [p.val_eq_real L ht,q.val_eq_real L ht]
    exact congrArg (fun x : ℝ => (x : WithBot ℝ))
      (congrFun (congrArg Prod.snd h) (.of L T))
  have heq : p = q := by
    rcases p with ⟨⟨f,_⟩,_⟩
    rcases q with ⟨⟨g,_⟩,_⟩
    have he' : @f = @g := by
      funext X _ L T
      exact hp L T
    cases he'
    rfl
  subst q
  rfl

instance localT2 : T2Space (LocalPair A v t) := view_embedding.t2Space

theorem place_cont (x : A) : Continuous (fun q : LocalPair A v t => q.place x) :=
  (continuous_apply x).comp view_embedding.continuous.fst

theorem price_cont [Finite X] (L : Layout Plane X) (T : X → A) :
    Continuous (fun q : LocalPair A v t => q.price.real L T) :=
  (continuous_apply (Raw.of L T)).comp view_embedding.continuous.snd

theorem pair_cont {B : Type*} [TopologicalSpace B] {g : B → LocalPair A v t}
    (hv : ∀ x, Continuous fun b => (g b).place x)
    (hp : ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
        Continuous fun b => (g b).price.real L T) : Continuous g :=
  view_embedding.isInducing.continuous_iff.mpr <|
    (continuous_pi hv).prodMk (continuous_pi (fun T : Raw A Plane => hp T.lay T.val))

end
end Erdos366.Prices.Laws
