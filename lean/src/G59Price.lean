import G59Scale

namespace Erdos366.ConeBridge
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I K X : Type} [Field K] {v : AbsoluteValue K ℝ} {Z : I → Type} {F : I → Finset Plane}

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost Erdos366.Prices.Cut NumberField
local notation "Qbar" => AlgebraicClosure ℚ
variable {ν : Type} {t : ℝ} [Fintype I] [Fintype X] [∀ i, Fintype (Z i)]
variable {S : (∀ i, Z i) → X → MvPolynomial ν K}
variable {a : ℕ → Plane}

def conePrice (i : K →+* Qbar) (H : Family ν Qbar) (L : Layout Plane X)
    (S : (∀ i, Z i) → X → MvPolynomial ν K) (w : ν → ℝ) (F : I → Finset Plane) : ℝ :=
  Cone.coneValue Z (Slots F) (fromLibrary (H.price w)) (Cone.finiteCut L)
    (Rear.lifted i S) (points F)

def deduction (Z : I → Type) [∀ i, Fintype (Z i)] (F : I → Finset Plane) (n : ℕ) : ℝ :=
  Cone.baseCost Z (Slots F) ((n : ℝ) • points F) 0

def observed (i : K →+* Qbar) (H : Family ν Qbar) (L : Layout Plane X)
    (S : (∀ i, Z i) → X → MvPolynomial ν K) (w : ν → ℝ) (F : I → Finset Plane)
    (a : ℕ → Plane) (n : ℕ) : ℝ :=
  value i H (Rear.arrange (a n) L (∀ i, Z i) Z (scaled F n))
    (Rear.attach (Equiv.refl _) (scaled F n) S) w

def Enclosed (F : I → Finset Plane) (a : ℕ → Plane) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i, a n ∈ convexHull ℝ (scaled F n i : Set Plane)

variable [∀ i, Nonempty (Z i)]

theorem observed_limit (i : K →+* Qbar) (H : Family ν Qbar) (L : Layout Plane X)
    (hs : Rear.separated S) (w : ν → ℝ)
    (hne : ∀ i, (F i).Nonempty) (hh : Enclosed F a) :
    Tendsto (fun n => observed i H L S w F a n - deduction Z F n)
      atTop (𝓝 (conePrice i H L S w F)) := by
  let : ∀ i, Nonempty (Slots F i) := fun j => (hne j).to_subtype
  have h := finite_limit (H.price w) L (Rear.separated_lift i hs) (points F)
  refine (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,Cone.net,observed,deduction]
  rw [← Rear.whole_eq, recorded_eq_raw _ _ _ _ (Nat.cast_pos.mpr hn) hne (hh n hn)]

/-- The reference charge is identical, even across variable types. -/
theorem difference_limit {μ : Type} (i : K →+* Qbar) (H : Family ν Qbar)
    (J : Family μ Qbar) (L : Layout Plane X) {T : (∀ i, Z i) → X → MvPolynomial μ K}
    (hs : Rear.separated S) (ht : Rear.separated T) (w : ν → ℝ) (u : μ → ℝ)
    (hne : ∀ i, (F i).Nonempty) (hh : Enclosed F a) :
    Tendsto (fun n => observed i H L S w F a n - observed i J L T u F a n)
      atTop (𝓝 (conePrice i H L S w F - conePrice i J L T u F)) := by
  have h := (observed_limit i H L hs w hne hh).sub (observed_limit i J L ht u hne hh)
  exact h.congr' (Eventually.of_forall fun n => sub_sub_sub_cancel_right _ _ _)

end
end Erdos366.ConeBridge
