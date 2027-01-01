import G59Price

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

abbrev Presentation (K : Type) [Field K] (Z : I → Type) (X ν : Type) :=
  Present K ((∀ i, Z i) × X) ν

def deformed (p : Presentation K Z X ν) : (∀ i, Z i) → X → MvPolynomial (Option ν) K :=
  fun d x => p.S (d,x)

def statePrice (i : K →+* Qbar) (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (L : Layout Plane X) (S : (∀ i, Z i) → X → MvPolynomial ν K)
    (w : ν → ℝ) (F : I → Finset Plane) (p : Presentation K Z X ν) (j : p.idx) : ℝ :=
  if p.formal j then conePrice i J L (deformed p) (pad w + p.u j) F
  else conePrice i H L S (w + p.u j ∘ some) F

def stateCost (i : K →+* Qbar) (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (L : Layout Plane X) (S : (∀ i, Z i) → X → MvPolynomial ν K)
    (w : ν → ℝ) (F : I → Finset Plane) (t : ℝ) (p : Presentation K Z X ν) : ℝ :=
  t * p.M + ∑ j, p.mass j * (statePrice i H J L S w F p j - conePrice i H L S w F)

def seenState (i : K →+* Qbar) (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (L : Layout Plane X) (S : (∀ i, Z i) → X → MvPolynomial ν K)
    (w : ν → ℝ) (F : I → Finset Plane) (p : Presentation K Z X ν) (j : p.idx)
    (a : ℕ → Plane) (n : ℕ) : ℝ :=
  if p.formal j then observed i J L (deformed p) (pad w + p.u j) F a n
  else observed i H L S (w + p.u j ∘ some) F a n

variable [∀ i, Nonempty (Z i)]

theorem state_limit (i : K →+* Qbar) (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (L : Layout Plane X) (hs : Rear.separated S) (w : ν → ℝ)
    (hne : ∀ i, (F i).Nonempty) (hh : Enclosed F a)
    {p : Presentation K Z X ν} (hp : Rear.separated (deformed p)) (j : p.idx) :
    Tendsto (fun n => seenState i H J L S w F p j a n - observed i H L S w F a n)
      atTop (𝓝 (statePrice i H J L S w F p j - conePrice i H L S w F)) := by
  cases h : p.formal j <;> simp only [seenState,statePrice,h,Bool.false_eq_true,↓reduceIte]
  · exact difference_limit i H H L hs hs _ _ hne hh
  · exact difference_limit i J H L hp hs _ _ hne hh

theorem amount_limit (i : K →+* Qbar) (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (L : Layout Plane X) (hs : Rear.separated S) (w : ν → ℝ) (t : ℝ)
    (hne : ∀ i, (F i).Nonempty) (hh : Enclosed F a)
    {p : Presentation K Z X ν} (hp : Rear.separated (deformed p)) :
    Tendsto (fun n => Other.amount i H J (Rear.arrange (a n) L (∀ i, Z i) Z (scaled F n))
      (Rear.attach (Equiv.refl _) (scaled F n) S) w
      (Rear.bodyState (Equiv.refl _) (scaled F n) p) t)
      atTop (𝓝 (stateCost i H J L S w F t p)) := by
  let f := fun j n => p.mass j * (seenState i H J L S w F p j a n - observed i H L S w F a n)
  exact (tendsto_const_nhds (x := t * p.M)).add (tendsto_finsetSum (f := f)
    Finset.univ fun j _ => (state_limit i H J L hs w hne hh hp j).const_mul _)

end
end Erdos366.ConeBridge
