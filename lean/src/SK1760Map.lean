import SK1755End
import SK1759End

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


open WindowPrice
set_option maxHeartbeats 1250000
set_option maxRecDepth 17000
variable (sys : System E) (pr : Finset Nat.Primes) (l : ℕ)
    {I : Type} [Fintype I] (j : I → Alphabet d)
omit [IsGalois ℚ E]

theorem observed1760 (p : Plan d G) :
    observedBase (restrictTo d (separated1598 d p) j) pr sys.C l =
      observedBase (restrictTo d p j) pr sys.C l := by
  rw [swapEq1598 d p j]
  have eq := anchored1598 d p j sys.C_transfer
  have left := swapBase1598 pr l _ _ eq 0
  have right := eq 0
  erw [add_zero,add_zero] at left right
  unfold observedBase
  erw [left,right]
  rfl

theorem capacity1760 (T : Type) [Fintype T] (p : Plan (blank1593 d T) G) :
    capacity d (separated1598 d (retain1595 d T p)) pr j l =
      capacity (blank1593 d T) p pr (letters1595 d T ∘ j) l := by
  unfold capacity
  refine congrArg (fun v : ℝ => v * batch G /
    normalizer (restrictTo (blank1593 d T) p (letters1595 d T ∘ j))) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_apply,now1595]
  rfl

theorem discrepancy1760 (T : Type) [Fintype T] (p : Plan (blank1593 d T) G)
    (w : Fin p.A → ℝ) :
    discrepancy230 d (separated1598 d (retain1595 d T p)) j pr sys.C w l =
      discrepancy230 (blank1593 d T) p (letters1595 d T ∘ j) pr sys.C w l := by
  unfold discrepancy230
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ (capacity1760 d pr l j T p)) rfl
  exact (observed1760 d sys pr l j (retain1595 d T p)).trans
    (congrArg (fun u => observedBase u pr sys.C l) (restrict1595 d T p j).symm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.observed1760
#print axioms Erdos366.Skeleton.Neutral.capacity1760
#print axioms Erdos366.Skeleton.Neutral.discrepancy1760
