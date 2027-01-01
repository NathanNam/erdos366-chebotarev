import SK1359End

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


theorem pageDrift1360 (p : PriceModel) :
    extra1195 pp S c + (pageEnv1195 pp).drift (up c) = extra1195 pp S 0 := by
  unfold extra1195 pageEnv1195
  rw [sum1346 p,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [add_assoc,← additive1346,← up_add,show a - (c + ((A i).level:ℝ)*S) + c =
    a - (0 + ((A i).level:ℝ)*S) from raise1356 A a S c i]

def initial1360 {a : ℝ} (j : M.I) (i : Ordinary1178 Q) :=
  nominal1229 P₀ (M.lab j) (M.b j) S (band1178 Q i)
    (tops1211 (U i).cut (oldTop1256 Q i) off) +
    extra1241 (p:=(U i).cut.parts) P₀ (U i).cut.I (M.b j)
      (up (site1257 Q (a:=a) S c i - (a + S)))

theorem wordDrift1360 {a : ℝ} (j : M.I) (i : Ordinary1178 Q) :
    initial1360 Q P₀ M U (a:=a) S c off j i +
      extra1241 (p:=(U i).cut.parts) P₀ (U i).cut.I (M.b j) (up c) =
    ordinary1311 Q P₀ U (a:=a) S off M j i := by
  unfold initial1360 ordinary1311
  rw [add_assoc]
  congr 1
  have h := restore1357 Q S c (a:=a) i
  unfold base1274 floor1273 at h
  rw [← h]
  unfold extra1241
  rw [additive1346,additive1346]
  abel

theorem totalDrift1360 (j : M.ι) :
    extra1195 pp S c + (∑ i, initial1360 Q P₀ M U (a:=a) S c off j.1 i) +
      (env1274 Q pp U (alphabet998 M P₀ j)).drift (up c) =
    extra1195 pp S 0 + ∑ i, ordinary1311 Q P₀ U (a:=a) S off M j.1 i := by
  unfold env1274
  rw [ProbeCalculus.Internal.drift_prod (M.series.lab j),
    add_add_add_comm, pageDrift1360 pp S c (M.series.lab j), sum1346 (M.series.lab j), ← sum_add_distrib]
  refine congrArg (extra1195 pp S 0 + ·) (sum_congr rfl fun i _ => ?_)
  rw [ProbeCalculus.Internal.drift_prod (M.series.lab j)]
  exact wordDrift1360 Q P₀ M U S c off j.1 i


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pageDrift1360
#print axioms Erdos366.Skeleton.Neutral.initial1360
#print axioms Erdos366.Skeleton.Neutral.wordDrift1360
#print axioms Erdos366.Skeleton.Neutral.totalDrift1360
