import SK226End
import SK280Scalars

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
open Erdos366.Prices.Cut
variable {K F X I : Type} [Fintype I] [Field K] [NumberField K] [Field F] {i : K →+* F}
  (U : Gauss.System i) {ι : Fin 2 × I → Type} [∀ j, Fintype (ι j)]
local notation "ν₀" => Var X ι
variable [Finite X] [Nonempty X]

/-- Evaluate the full powers in the original padded arena. Only the weights
of the signal coordinates need to agree. The auxiliary variable is ignored
by the padded trial, and its marker variables are units. -/
theorem padPower280 (R : Rig F X ι) (w : Option ν₀ → ℝ)
    (hs : ∀ i k, 0 < w (some (.inl ⟨i,k⟩)))
    (v : ∀ j, ι j → ℝ) (hv : ∀ j k, w (some (.inl ⟨j,k⟩)) = v j k) :
    powerCostBody280 U R w =
      padBody226 R.trial U.arena U.cold (PowerPrice.extend X v 0) := by
  let p := PowerPrice.extend X v 0
  let z := fun l : ν₀ => U.arena.x (pad p) (some l)
  have he : sig z = sig (U.arena.x w ∘ some) := by
    funext j k
    simp only [sig, z, Function.comp_apply, Arena.x, hv]
    rfl
  have hm (j : Fin 2 × I) (k : Fin (Nat.card X)) :
      U.cold.av (PowerPrice.mark z j k) = 1 := by
    unfold PowerPrice.mark
    split
    · exact map_one _
    · unfold z
      rw [U.generic_cold.av_x]
      change Real.exp (-(0:ℝ)) = 1
      rw [neg_zero,Real.exp_zero]
  unfold powerCostBody280 padBody226
  refine Finset.sum_congr rfl fun j _ => congrArg (Leg.atSite · (up (R.top j))) ?_
  symm
  rw [← Leg.series_zero_pen (L := U.cold.lab) (live280 U w hs R j)]
  apply ((padTrial226 R.trial).gen_leg ..).unique
  let f := R.signal U.arena.emb (sig (U.arena.x w ∘ some)) j
  have hc : (fun (k : Fin (Nat.card X)) x =>
      U.arena.eval (pad p) (MvPolynomial.rename some (R.trial.coeff j k x))) =
      fun k => PowerPrice.mark z j k • f ^ k.val := by
    funext k x
    rw [padEval226, R.trial_eval]
    change PowerPrice.mark z j k * R.signal U.arena.emb (sig z) j x ^ k.val = _
    rw [he]
    rfl
  erw [hc]
  exact (Leg.gen_series_card U.cold.lab f (pen := 0) rfl).rescale fun k =>
    (hm j k).trans (by simp)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padPower280
