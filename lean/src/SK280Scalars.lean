import SK255End
import SK279End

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
variable {K F X I : Type} [Fintype I] [Field K] [NumberField K] [Field F] {i : K →+* F}
  (U : Gauss.System i) {ι : Fin 2 × I → Type} [∀ j, Fintype (ι j)]
local notation "ν₀" => Var X ι

theorem marker280 (w : Option ν₀ → ℝ)
    (hm : ∀ i k, 0 ≤ w (some (.inr (i,k)))) (j : Fin 2 × I) (k : Fin (Nat.card X)) :
    U.cold.av (PowerPrice.mark (U.arena.x w ∘ some) j k) ≤ 1 := by
  unfold PowerPrice.mark
  split
  · exact (map_one U.cold.av).le
  · rw [Function.comp_apply,U.generic_cold.av_x,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hm _ _)

theorem live280 (w : Option ν₀ → ℝ)
    (hs : ∀ i k, 0 < w (some (.inl ⟨i,k⟩))) (R : Rig F X ι)
    (j : Fin 2 × I) (x : X) :
    U.cold.av (R.signal U.arena.emb (sig (U.arena.x w ∘ some)) j x) ≤ 1 := by
  refine (R.av_signal_lt U.cold _ _ _ zero_lt_one ?_ x).le
  intro k
  rw [sig,Function.comp_apply,U.generic_cold.av_x,Real.exp_lt_one_iff]
  exact neg_neg_of_pos (hs _ _)

variable [Finite X] [Nonempty X]

/-- Pay once for each full power leg at the original site. -/
def powerCostBody280 (R : Rig F X ι) (w : Option ν₀ → ℝ) : Body U.cold.lab X :=
  ∑ j, (Leg.power U.cold.lab
    (R.signal U.arena.emb (sig (U.arena.x w ∘ some)) j)).atSite (up (R.top j))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marker280
#print axioms Erdos366.Skeleton.Neutral.live280
#print axioms Erdos366.Skeleton.Neutral.powerCostBody280
