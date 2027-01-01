import SK213Floor
import SK213Noise
import SK213Moments

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open scoped BigOperators
omit [IsGalois ℚ E]
variable {X Y F : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (U : X → 𝓞 E) (z : Y → 𝓞 E) {p : ℕ} (hp : p ≠ 0)
    (r : X → F) (est : (E →+* ℂ) → F → ℂ) (μ : (E →+* ℂ) → ℂ)

omit [NumberField E] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
theorem prefix213 (p : ℕ) (hr : ∀ t t', r t = r t' → (p : 𝓞 E) ∣ U t - U t')
    (v w : X × Y) (he : r v.1 = r w.1) :
    (p : 𝓞 E) ∣ plus213 U z p v - plus213 U z p w := by
  unfold plus213
  rw [add_sub_add_comm,← mul_sub]
  exact dvd_add (hr _ _ he) (dvd_mul_right ..)

omit [NumberField E] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
include hp in
theorem split213 (σ : E →+* ℂ) (v : X × Y) :
    residue213 (plus213 U z p) p (fun w => r w.1) (fun τ t => est τ t + μ τ) σ v =
      residue213 U p r est σ v.1 + (σ (z v.2) - μ σ) := by
  have hn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  unfold residue213 plus213
  push_cast
  rw [map_add,map_mul,map_natCast,add_div,mul_div_cancel_left₀ _ hn]
  ring

include hp in
/-- A single literal sum tap, already divided by its prefix in the
encoder, with a separate noise center at every embedding. -/
theorem rounded213 {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {A : Env X} {B : Env Y} {J : Sector} {a b : ℝ}
    (hr : ∀ t t', r t = r t' → (p : 𝓞 E) ∣ U t - U t')
    (s : (E →+* ℂ) → ℝ) (hab : a ≤ b) (hs : ∀ σ, 0 ≤ s σ)
    (ht : ∀ σ, A.Typed J (residue213 U p r est σ)) (hz : B.Typed J z)
    (hU : ∀ σ, (𝔼 t, ‖residue213 U p r est σ t‖^2) ≤ Real.exp (s σ)^2)
    (hZ : ∀ σ : E →+* ℂ, (𝔼 t, ‖σ (z t) - μ σ‖^2) ≤ Real.exp (s σ)^2) :
    (Read.tap (up b) (fun _ => plus213 U z p) : Read L (fun _ => A.prod B)).Bound
      (Read.tap (up a) (fun _ => plus213 U z p) ⊔ Read.tap (up b) (fun _ v => r v.1))
      (Asymptotic.const u (J.mass*(b-a)* ∑ σ, (s σ + Real.log 2 + 7))) := by
  refine floor213 L (plus213 U z p) hp (fun v => r v.1) (fun τ t => est τ t + μ τ)
    (prefix213 U z r p hr) (fun σ => s σ + Real.log 2) hab
    (fun σ => add_nonneg (hs σ) (Real.log_nonneg (by norm_num))) ?_ ?_
  · intro σ v w h
    rw [split213 U z hp r est μ, split213 U z hp r est μ, ht σ h.1,hz h.2]
  · intro σ
    simp_rw [split213 U z hp r est μ]
    exact moment213 _ (fun t => σ (z t) - μ σ) (hU σ) (hZ σ)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefix213
#print axioms Erdos366.Skeleton.Neutral.split213
#print axioms Erdos366.Skeleton.Neutral.rounded213
