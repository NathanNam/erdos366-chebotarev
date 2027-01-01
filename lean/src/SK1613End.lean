import SK1613Split
import SK1603End
import SK1612End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
variable (T : Type) [Fintype T] (sys : WindowPrice.System E) (pr : Finset Nat.Primes)
variable (p₀ : ℕ → ℕ) (cap : ℝ)

theorem blankMean1613 (q : ∀ G : ℕ, Fin (G^2) → Plan (blank1593 d T) G)
    (hc : 0 < cap) (hu : candidateUpper1529 (blank1593 d T) sys p₀ pr cap
      (fun G j => XZ (blank1593 d T) (q G j))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ j : Fin (G^2),
      ∀ H : ℝ, 0 ≤ H → H ≤ cap →
      let u := restrictTo (blank1593 d T) (q G j) (spare1595 d T)
      (prefixMean G fun l =>
        increment (blankPart1613 d T (q G j)) sys pr l (1 : Matrix T T (𝓞 E)) (fun _ => H) -
          (Fintype.card T:ℝ) * H * fee u pr l) ≤ ε := by
  intro ε he
  have hi : Function.Injective (spare1595 d T ∘ Sum.inr) :=
    (spareInject1595 d T).comp Sum.inr_injective
  filter_upwards [allSubsets1603 (blank1593 d T) sys p₀ pr cap q hc hu ε he]
    with G hs j H hp hcap
  refine blankCost1612 (blankPart1613 d T (q G j)) sys pr d.mesh (Fintype.card L)
    (Gal(E/ℚ)) hp hcap ?_
  have ha := hs j T (spare1595 d T ∘ Sum.inr) hi
  have h₁ : (factors (scaledMass (blank1593 d T)) (reserveDepth (blank1593 d T) p₀ G) ∘
      (spare1595 d T ∘ Sum.inr)) = (fun _ : T => 1) :=
    funext fun i => (blankMarks1595 d T i p₀ G).2
  have h₂ : (marks242 (blank1593 d T) ∘ (spare1595 d T ∘ Sum.inr)) =
      (fun _ : T => 0) := funext fun i => (blankMarks1595 d T i p₀ G).1
  dsimp only at ha
  rw [h₁,h₂] at ha
  exact ha

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blankMean1613
