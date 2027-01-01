import SK1284End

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
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

def sensor1285 (u : Fin Q.k) (z : sample1254 pp)
    (j : Fin (levels1276 Q u)) (i : col1276 Q u) :=
  let C := Q.c u
  e (arg1162 (A (C.page j)) (C.col j i) ((pp (C.page j)).pr (z (C.page j))))

def data1285 (τ : K →+* ℂ) (u : Fin Q.k) (s : sample1254 pp) :=
  input1187 Q τ u (fun i => (pp i).pr (s i))

theorem liftData1285 :
    old1171 (H:=pool1268 Q U (letters996 P₀ b)) (D:=col1276 Q) (N:=levels1276 Q)
      (sensor1285 Q pp e) = lift1280 Q pp P₀ U b e := rfl

theorem integral1285 (u : Fin Q.k) (s : sample1254 pp)
    (j : Fin (levels1276 Q u)) (i : col1276 Q u) :
    IsIntegral ℤ (sensor1285 Q pp e u s j i) :=
  (((Q.c u).legs j i).1.2 ((pp _).pr (s _))).map e.toIntAlgHom

theorem reverse1285 (τ : F →+* ℂ) (u : Fin Q.k) :
    rev1142 τ (sensor1285 Q pp e u) = data1285 Q pp (τ.comp e) u := rfl

theorem bound1285 :
    ∀ᶠ C : ℝ in atTop, 0 ≤ C ∧ ∀ {B : Type} [Field B] (d : K →+* B)
      (τ : B →+* ℂ) u s j i, ‖τ (sensor1285 Q pp d u s j i)‖ ≤ C := by
  have h : ∀ᶠ C : ℝ in atTop, ∀ (σ : K →+* ℂ) u s j i,
      ‖sensor1285 Q pp σ u s j i‖ ≤ C :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with C hC h0
  exact ⟨h0,fun {_} _ d τ => hC (τ.comp d)⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sensor1285
#print axioms Erdos366.Skeleton.Neutral.data1285
#print axioms Erdos366.Skeleton.Neutral.liftData1285
#print axioms Erdos366.Skeleton.Neutral.integral1285
#print axioms Erdos366.Skeleton.Neutral.reverse1285
#print axioms Erdos366.Skeleton.Neutral.bound1285
