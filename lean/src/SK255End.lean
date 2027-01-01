import SK255Body
import SK255Scalars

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


open Gauss PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K F X : Type} [Field K] [NumberField K] [Field F] {i : K →+* F}
  (U : Gauss.System i) {ι : Fin 2 → Type} [∀ j, Fintype (ι j)]
local notation "ν₀" => Var X ι
variable [Algebra ℚ F] [Finite X] [Nonempty X]

/-- Charge just the two full power legs at the original sites. -/
def powerCostBody255 (R : Rig F X ι) (w : Option ν₀ → ℝ) : Body U.cold.lab X :=
  ∑ j, (Leg.power U.cold.lab
    (R.signal U.arena.emb (sig (U.arena.x w ∘ some)) j)).atSite (up (R.top j))

/-- Cold membership for the actual two-variable twist. The auxiliary
weight may be negative if the two selected coordinates pay for it. -/
theorem cold255 (R : Rig F X ι) (h : ℝ) (ht : ∀ j, R.top j = h)
    (w : Option ν₀ → ℝ) (hs : ∀ i k, 0 < w (some (.inl ⟨i,k⟩)))
    (hm : ∀ i k, 0 ≤ w (some (.inr (i,k))))
    (a : ι 0) (b : ι 1) (c : F) (B : ℕ)
    (hp : 0 ≤ w none + (w (some (.inl ⟨0,a⟩)) + w (some (.inl ⟨1,b⟩)))) :
    (deform197 R.trial (wire250 (S:=Fin 2) R B (pairPoly252 a b c))).mapCoeff
      (U.arena.eval w) ∈ (powerCostBody255 U R w).lower := by
  let : Algebra ℚ U.cold.lab.K := inferInstanceAs (Algebra ℚ U.B)
  exact powerBody255 (L:=U.cold.lab) R (up h) (fun j => congrArg up (ht j))
    (rat255 U) B (pairPoly252 a b c) U.arena.emb (U.arena.x w)
    (live255 U w hs R) (twistGuard255 U w hs a b c hp) (marker255 U w hm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.powerCostBody255
#print axioms Erdos366.Skeleton.Neutral.cold255
