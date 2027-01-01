import SK1352End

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

variable (b : ∀ j, Body (M.series.lab j) (whole1273 Q pp U (alphabet998 M P₀ j)))
    (w : ∀ i j, Body (M.series.lab j) (sample1254 pp × letters1350 Q (alphabet998 M P₀ j) i))

def context1353 : ProbeCalculus.Internal.Ctx M.series
    (fun j => whole1273 Q pp U (alphabet998 M P₀ j)) where
  A j := env1274 Q pp U (alphabet998 M P₀ j)
  b j := Body.view (M.series.lab j) (view1273 Q pp U (alphabet998 M P₀ j) S 0 off) + b j
  sep := .of_forall fun j => (Body.sep_view (separates1273 Q pp U (alphabet998 M P₀ j) S 0 off)).add_right _

def full1353 :=
  let B := fun i => fresh1330 (Q.c i).sector (alphabet998 M P₀) (levels1328 Q S i) (w i)
  attach1247 (joined1248 B) (context1353 Q pp P₀ M U S off b) (fun _ => Prod.fst)

theorem placed1353 (j : M.ι) :
    (full1353 Q pp P₀ M U S off b w).b j =
    stacked1351 Q pp U (alphabet998 M P₀ j) S off (M.series.lab j) (b j) (fun i => w i j) := by
  simp only [full1353,attach1247,ProbeCalculus.Internal.Ctx.more,
    ProbeCalculus.Internal.Ctx.prod,arrays1247,joined1248,fresh1330,context1353,stacked1351,
    Body.comap_sum,Body.comap_comap,Function.comp_def,taps1350]

theorem joint1353 :
    (full1353 Q pp P₀ M U S off b w).price = Asymptotic.mk M.U
      (fun j => (stacked1351 Q pp U (alphabet998 M P₀ j) S off (M.series.lab j) (b j)
        (fun i => w i j)).cost (env1350 Q pp U (alphabet998 M P₀ j))) := by
  apply congrArg (Asymptotic.mk M.U)
  funext j
  rw [placed1353]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.context1353
#print axioms Erdos366.Skeleton.Neutral.full1353
#print axioms Erdos366.Skeleton.Neutral.placed1353
#print axioms Erdos366.Skeleton.Neutral.joint1353
