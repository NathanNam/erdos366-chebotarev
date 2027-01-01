import SK1355End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 1350000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type) 
    (S c off : ℝ)

open Sensor Profile ProbeCalculus.Internal.Ctx


theorem raise1356 (A : Fin n → Test1162 K) (a S c : ℝ) (i : Fin n) :
    shifts1256 A a S c i + c = shifts1256 A a S 0 i := by
  unfold shifts1256
  ring

theorem pages1356 [Finite L] (j : M.ι) :
    (((sheets1254 pp M (shifts1256 A a S c)).b j).comap
      (Prod.fst : whole1273 Q pp U L → _)).shift (up c) =
    Body.view (M.series.lab j) (pageViews1273 Q pp U L S 0) := by
  simp only [sheets1254, pageViews1273, Body.view_join, Body.comap_sum, Body.sum_shift]
  refine sum_congr rfl fun i _ => ?_
  rw [Body.comap_comap, ← Body.comap_shift, Body.shift_shift, ← up_add, raise1356,
    Body.shift_view, Body.comap_view]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raise1356
#print axioms Erdos366.Skeleton.Neutral.pages1356
