import SK1006End
import OAI.NumberTheory.Beal.Sensor.Raise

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


variable {X : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}


include C in
theorem drift1007 (A : ∀ j, Env (X j)) {t : ℝ} (ht : 0 ≤ t) :
    Asymptotic.mk u (fun j =>
      ((A j).prod (Env.pi (fun _ : U => Env.atom I (Y j)))).drift (up t)) =
    Asymptotic.mk u (fun j => (A j).drift (up t)) +
      tapBill986 u I Y (fun _ : U => t) := by
  rw [← Read.cost_tap_drift (L:=C) (A:=fun j => (A j).prod
    (Env.pi (fun _ : U => Env.atom I (Y j)))) ht,
    Read.cost_tap_id_prod (A:=A) (B:=fun j => Env.pi (fun _ : U => Env.atom I (Y j))),
    Read.cost_tap_drift (L:=C) (A:=A) ht,
    ← Read.pi_tap_id (A:=fun _ : U => fun j => Env.atom I (Y j))]
  exact congrArg _ (noiseCost986 C I Y (fun _ : U => t) (fun _ => ht))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.drift1007
