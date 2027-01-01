import SK1638End
import SK1584End
import SK1646End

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


open WindowPrice Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
omit [IsGalois ℚ E]
variable {C : Type} [Fintype C] (r : Readings E C G)
  (pr : Finset Nat.Primes) (l : ℕ) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
local notation "Id₁" => (1 : Matrix C C (𝓞 E))

theorem absorb1657 {s t : ℝ} (h : s ≤ t) :
    (extension r Id₁ (fun _ => s)).read Z ≤ (extension r Id₁ (fun _ => t)).read Z := by
  simp only [extension,Test.read_sum,Test.read_tap]
  refine Finset.sup_mono_fun fun a _ => Finset.sup_mono_fun fun b _ =>
    Finset.sup_mono_fun fun i _ => ?_
  exact Tap.read_mono Z _ (add_le_add_right h _)

theorem shifted1657 (s : ℝ) :
    r.background.read Z ⊔
      (readings229 (r.markers + prefixes r pr l) (row229 r Id₁)
        (fun i => r.floor i.1.1 + s)).read Z =
    (base (shiftObs187 r s) pr l).read Z := by
  rw [← Test.read_add,shiftBase187]
  have ha : r.background + (r.markers + prefixes r pr l) = prior228 r pr l :=
    (add_assoc _ _ _).symm
  have ht := same229 (r:=r) (pr:=pr) (l:=l) (M:=Id₁)
    (u:=fun i => r.floor i.1 + s)
  unfold readings229 at *
  rw [← add_assoc,ha,ht]
  rfl

theorem mid1657 {s : ℝ} (h : 0 ≤ s) :
    (middle1638 r pr l s).read Z = (base (shiftObs187 r s) pr l).read Z := by
  rw [middle1638,base1638,shiftBase187,Test.read_add,Test.read_add,sup_assoc,
    sup_eq_right.mpr (absorb1657 r Z h)]
  exact (Test.read_add _ _ _).symm

theorem raised1657 (s : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (base (shiftObs187 r s) pr l +
      extension (shiftObs187 r s) Id₁ (fun _ => b)).read Z =
    (base (shiftObs187 r (s+b)) pr l).read Z := by
  rw [shiftExt187,shiftBase187,shiftBase187]
  change ((prior228 r pr l + extension r Id₁ (fun _ => s) + extension r Id₁ (fun _ => s+b)).read Z) =
    ((prior228 r pr l + extension r Id₁ (fun _ => s+b)).read Z)
  rw [Test.read_add,Test.read_add,sup_assoc,
    sup_eq_right.mpr (absorb1657 r Z (le_add_of_nonneg_right hb)),Test.read_add]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.absorb1657
#print axioms Erdos366.Skeleton.Neutral.shifted1657
#print axioms Erdos366.Skeleton.Neutral.mid1657
#print axioms Erdos366.Skeleton.Neutral.raised1657
