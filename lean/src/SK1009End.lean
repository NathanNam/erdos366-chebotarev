import SK1008End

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


def rawBill1009 (b : ∀ j, Body (C.lab j) (X j))
    (q : ∀ j, Body (C.lab j) (X j × (U → Y j))) (A : ∀ j, Env (X j)) :=
  Asymptotic.mk u (fun j => (joined1008 h (b j) (q j)).cost
    ((A j).prod (Env.pi (fun _ : U => Env.atom I (Y j)))))

theorem translate1009 {b : ∀ j, Body (C.lab j) (X j)} (hb : ∀ j, (b j).Sep)
    (q : ∀ j, Body (C.lab j) (X j × (U → Y j))) (A : ∀ j, Env (X j))
    {t : ℝ} (ht : 0 ≤ t) :
    rawBill1009 C I Y (fun k => h k+t) (fun j => (b j).shift (up t))
      (fun j => (q j).shift (up t)) A =
    rawBill1009 C I Y h b q A +
      (Asymptotic.mk u (fun j => (A j).drift (up t)) + tapBill986 u I Y (fun _ : U => t)) := by
  rw [← drift1007 C I Y A ht,rawBill1009,rawBill1009,← Asymptotic.mk_add]
  refine congrArg _ (funext fun j => ?_)
  rw [← translate1008,Costs.cost_shift _ (sep1008 h (hb j) (q j))]

theorem compare1009 {b : ∀ j, Body (C.lab j) (X j)} (hb : ∀ j, (b j).Sep)
    (q : ∀ j, Body (C.lab j) (X j × (U → Y j))) (A : ∀ j, Env (X j)) :
    rawBill1009 C I Y h b q A ≤ bill989 C I Y h b q A := by
  apply Asymptotic.mk_mono
  refine .of_forall fun j => ?_
  exact Costs.cost_mono _ (sep1008 h (hb j) (q j))
    ((Body.sep_tap _).add_right _) (le_add_of_nonneg_left (Body.nonneg _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawBill1009
#print axioms Erdos366.Skeleton.Neutral.translate1009
#print axioms Erdos366.Skeleton.Neutral.compare1009
