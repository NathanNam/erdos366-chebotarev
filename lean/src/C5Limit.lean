import C5Place
import C5Ray

namespace Erdos366.Prices.Cone
open Erdos366.Prices.Body OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K I D A B Z : Type} [Field K] {v : AbsoluteValue K ℝ}

variable [Fintype I] (X J : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (J i)]

/-- The difference at finite radius in the definition of the cone price. -/
def net (P : Functional circleWidth v) (C : Cuts A) (U : (∀ i, X i) → A → K)
    (z : ∀ i, J i → Plane) (t : ℝ) : ℝ :=
  raw X J P C U (t • z) - baseCost X J (t • z) 0

/-- The candidate finite value. The theorem cone_limit proves convergence to it. -/
def coneValue (P : Functional circleWidth v) (C : Cuts A) (U : (∀ i, X i) → A → K)
    (z : ∀ i, J i → Plane) : ℝ :=
  ⨅ t : ℝ, net X J P C U z (max t 0)

variable {H : Type} {r : ℕ} [Fintype A] {L : Layout H A} {k : Fin r → H}
    {S : (∀ i, X i) → Coordinates A r → K} {y : H → Plane}

theorem cone_ray (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (hs : Terms (front L k y) v S) (z : ∀ i, J i → Plane) :
    AntitoneOn (net X J P (front L k y) S z) (Set.Ici 0) ∧
    Tendsto (net X J P (front L k y) S z) atTop (𝓝 (coneValue X J P (front L k y) S z)) := by
  let f (t : ℝ) := raw X J P (front L k y) S (t • z) - t * baseCost X J z 0
  have he (t : ℝ) (ht : 0 ≤ t) : f t = net X J P (front L k y) S z t := by
    rw [net,base_scale X J z ht]
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    rintro x - w - a b ha hb hab
    have hm := raw_mix X J P L k S hv hs y y (x • z) (w • z) ha hb hab
    rw [← add_smul,hab,one_smul,smul_smul,smul_smul,← add_smul] at hm
    simp only [f,smul_eq_mul]
    linarith only [hm]

  obtain ⟨l,u,h⟩ := uniform X J hv P (front_mass _ _ _) hs
  obtain ⟨hanti,hl⟩ := ray_limit hconv (l := l) (u := u)
    (fun t ht => by rw [he t ht]; exact h (t • z))
  constructor
  · intro x hx w hw hxw
    rw [← he x hx, ← he w hw]
    exact hanti hx hw hxw
  · have e : (fun t : ℝ => f (max t 0)) = fun t : ℝ => net X J P (front L k y) S z (max t 0) :=
      funext fun t => he _ (le_max_right t 0)
    rw [e] at hl
    exact hl.congr' ((eventually_ge_atTop (0:ℝ)).mono he)

theorem cone_limit (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (hs : Terms (front L k y) v S) (z : ∀ i, J i → Plane) :
    Tendsto (net X J P (front L k y) S z) atTop (𝓝 (coneValue X J P (front L k y) S z)) :=
  (cone_ray X J hv P hs z).2

theorem cone_convex (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (hs : Terms (front L k y) v S) (z : ∀ i, J i → Plane) :
    ConvexOn ℝ Set.univ (fun x => coneValue X J P (front L k x) S z) := by
  refine ⟨convex_univ, ?_⟩
  rintro x - w - a b ha hb hab
  have h (x) := cone_limit X J hv P (reposition hs x) z
  refine le_of_tendsto_of_tendsto' (h _) (((h x).const_mul a).add ((h w).const_mul b)) ?_
  intro t
  have hm := raw_mix X J P L k S hv hs x w (t • z) (t • z) ha hb hab
  rw [← add_smul a b (t • z),hab,one_smul] at hm
  dsimp only [net]
  linarith only [hm,congrArg (fun c => c * baseCost X J (t • z) 0) hab]

end
end Erdos366.Prices.Cone
