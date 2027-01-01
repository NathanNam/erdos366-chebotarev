import SK1615Choice
import SK1614End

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
open scoped NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 575000
set_option maxRecDepth 14000
local notation "Y₀" => Extra (Padded d)

theorem costs1615 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (p : Plan (blank1593 d Y₀) G)
    (M : Rows d) (hm : Function.Bijective M.mulVec)
    (q : Fin (Count d) → ℕ) (H : ℝ) (h : Fin (Count d) → ℝ)
    (hH : 0 ≤ H) (hh : ∀ i, 0 ≤ h i) (R : ℕ → ℝ) {a b c : ℝ} (hg : 0 < G) :
    let u := restrictTo (blank1593 d Y₀) p (spare1595 d Y₀)
    let s : Alphabet d → ℝ := factors (scaledMass d) (reserveDepth d p₀ G)
    (prefixMean G fun l => increment (blankPart1613 d Y₀ p) sys pr l (1 : Matrix Y₀ Y₀ (𝓞 E)) (fun _ => H) - (Fintype.card Y₀ : ℝ) * H * fee u pr l) ≤ a →
    discrepancy d (XZ d (retain1595 d Y₀ p)) sys p₀ pr M h ≤ b →
    (prefixMean G fun l => R l - ∑ i, (H-h i) * (fee u pr l + (gamma M s (· < ·) i +
      (Module.finrank ℚ E : ℝ) * Real.log (q i)))) ≤ c →
    (prefixMean G fun l => front1613 d Y₀ sys pr p l M H h + R l -
      H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G)) ≤
      delta1614 d M q H h + (a + b + c) := by
  intro u s hY hF hR
  rw [← identEq1615 E Y₀] at hY
  let Y := fun l => increment (blankPart1613 d Y₀ p) sys pr l
    (ident1615 E Y₀) (fun _ => H)
  let F := fun l => increment (XZ d (retain1595 d Y₀ p)) sys pr l M h
  have eq : (fun l => front1613 d Y₀ sys pr p l M H h + R l -
      H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G)) =
      fun l => Y l + F l + R l -
      H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) :=
    funext fun l => congrArg (fun t => t + R l -
      H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G))
      (frontSplit1613 d Y₀ sys pr p l M hm H h hH hh)
  rw [eq]
  exact mean1614 d p₀ pr p M hm q H h Y F R hg hY hF hR

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.costs1615
