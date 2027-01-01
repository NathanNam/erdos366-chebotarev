import SK1611End
import SK1595End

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

def blankPart1613 (q : Plan (blank1593 d T) G) : Readings E T G :=
  restrictTo (blank1593 d T) q (spare1595 d T ∘ Sum.inr)

def front1613 (q : Plan (blank1593 d T) G) (l : ℕ) (M : Rows d)
    (H : ℝ) (h : Fin (Count d) → ℝ) : ℝ :=
  increment (restrictTo (blank1593 d T) q (spare1595 d T)) sys pr l
    (pad232 (Equiv.refl (Alphabet d ⊕ T)) M) (Sum.elim h (fun _ => H))

theorem frontSplit1613 (q : Plan (blank1593 d T) G) (l : ℕ) (M : Rows d)
    (hm : Function.Bijective M.mulVec) (H : ℝ) (h : Fin (Count d) → ℝ)
    (hp : 0 ≤ H) (hh : ∀ i, 0 ≤ h i) :
    front1613 d T sys pr q l M H h =
      increment (blankPart1613 d T q) sys pr l (1 : Matrix T T (𝓞 E)) (fun _ => H) +
      increment (XZ d (retain1595 d T q)) sys pr l M h := by
  rw [← retained1595 d T q, add_comm]
  exact split1611 (blank1593 d T) q (spare1595 d T) (Equiv.refl (Alphabet d ⊕ T))
    sys pr l M hm h hh (fun _ => H) (fun _ => hp)

theorem fee1613 (q : Plan (blank1593 d T) G) (l : ℕ) :
    fee (blankPart1613 d T q) pr l =
      fee (restrictTo (blank1593 d T) q (spare1595 d T)) pr l := by
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blankPart1613
#print axioms Erdos366.Skeleton.Neutral.front1613
#print axioms Erdos366.Skeleton.Neutral.frontSplit1613
#print axioms Erdos366.Skeleton.Neutral.fee1613
