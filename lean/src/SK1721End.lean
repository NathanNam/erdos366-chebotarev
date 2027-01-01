import SK1638End
import SK1615Choice
import SK228Invert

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
omit [IsGalois ℚ E]
set_option maxHeartbeats 700000
variable {C A : Type} [Fintype C] [Fintype A] (r : Readings E C G)
  (pr : Finset Nat.Primes) (l : ℕ) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  (M : Matrix A C (𝓞 E)) (h : A → ℝ) (α : Fin r.A) (b : Fin (batch G))

theorem typed1721 (m : C → 𝓞 E) :
    r.env.Typed r.out (signal r α b m) := by
  exact (literal r α b m).typed

theorem vector1721 (i : A) :
    Read.tap (up (r.floor α + h i)) (fun _ => signal r α b (M i)) ≤
      (extension r M h).read Z := by
  refine Read.le_iff.mpr fun W u hu => World.sees_tap.mpr ⟨hu.assigns, ?_⟩
  exact ((seesVectors228 r M h Z).mp hu).2 α b i

theorem literal1721 (i : A) :
    Read.tap (up (r.floor α + h i)) (fun _ => signal r α b (M i)) ≤
      (base r pr l + extension r M h).read Z := by
  rw [Test.read_add]
  exact (vector1721 r Z M h α b i).trans le_sup_right

theorem floor1721 (c : C) :
    Read.tap (up (r.floor α)) (fun _ => signal r α b (ident1615 E C c)) ≤
      (base r pr l).read Z := by
  rw [base1638, Test.read_add]
  have ht := vector1721 r Z (ident1615 E C) (fun _ => 0) α b c
  rw [add_zero] at ht
  exact ht.trans le_sup_right

theorem coordinate1721 (c : C) :
    Read.tap (up (r.floor α)) (fun _ => signal r α b (ident1615 E C c)) ≤
      (base r pr l + extension r M h).read Z := by
  rw [Test.read_add]
  exact (floor1721 r pr l Z α b c).trans le_sup_left

theorem markers1721 :
    r.markers.read Z ≤ (base r pr l + extension r M h).read Z := by
  simp only [base, Test.read_add]
  exact (((le_sup_right.trans le_sup_left).trans le_sup_left).trans le_sup_left)

theorem middle1721 (s : ℝ) (c : C) :
    Read.tap (up (r.floor α + s)) (fun _ => signal r α b (ident1615 E C c)) ≤
      (middle1638 r pr l s).read Z := by
  exact literal1721 r pr l Z (ident1615 E C) (fun _ => s) α b c

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.typed1721
#print axioms Erdos366.Skeleton.Neutral.vector1721
#print axioms Erdos366.Skeleton.Neutral.literal1721
#print axioms Erdos366.Skeleton.Neutral.floor1721
#print axioms Erdos366.Skeleton.Neutral.coordinate1721
#print axioms Erdos366.Skeleton.Neutral.markers1721
#print axioms Erdos366.Skeleton.Neutral.middle1721
