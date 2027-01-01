import SK944End
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.Cone.Geometry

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {ι U : Type} {u : Ultrafilter ι} (C : Series u) [Fintype U]
    (I : Sector) (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)]
    (h : U → ℝ)
set_option maxHeartbeats 6700000
set_option maxRecDepth 35000

def noise986 : Read C (fun j => Env.pi (fun _ : U => Env.atom I (Y j))) :=
  Read.pi (A:=fun _ : U => fun j => Env.atom I (Y j))
    (fun k => Read.tap (up (h k)) (fun _ => id))

def tapBill986 (u : Ultrafilter ι) (I : Sector) (Y : ι → Type) (h : U → ℝ) :=
  Asymptotic.mk u (fun j => ∑ k, I.mass * h k * log (Nat.card (Y j)))

theorem noiseCost986 (hh : ∀ k, 0 ≤ h k) :
    (noise986 C I Y h).cost = tapBill986 u I Y h := by
  unfold noise986 tapBill986
  rw [Read.pi_cost, mk_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Read.cost_tap_atom]
  simp only [temp_up, max_eq_left (hh k), Sector.width_const]

theorem access986 (k : U) {Z : ι → Type} (g : ∀ j, Y j → Z j) :
    Read.tap (up (h k)) (fun j z => g j (z k)) ≤ noise986 C I Y h := by
  apply Read.le_iff.mpr
  intro W z H
  exact sees_tap.mpr ⟨H.assigns,(sees_tap.mp (sees_pi.mp H k)).2.map g⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noise986
#print axioms Erdos366.Skeleton.Neutral.tapBill986
#print axioms Erdos366.Skeleton.Neutral.noiseCost986
#print axioms Erdos366.Skeleton.Neutral.access986
