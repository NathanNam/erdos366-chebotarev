import SK1326End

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

open Degree
attribute [local instance] Roots1292.field Roots1292.nf Roots1292.gal Degree.penaltyTheory
set_option maxHeartbeats 4700000
variable {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
  (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q))
  (he : ∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j))
  (hc : ∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι)

open Sensor Profile ProbeCalculus.World
local notation "Ω" => AlgebraicClosure K
variable (u : Fin Q.k) (M : ScaledModel v κ) (ψ : AlgebraicClosure K →+* M.B)
    (T : M.ι → Type) (p : ∀ j, T j → ∀ t, (A t).X)
    (V : Fin ((Q.c u).n+1) → col1276 Q u → M.I → M.B)
local notation "N" => levels1276 Q u
local notation "D" => col1276 Q u
local notation "Λ" => Fin (N+1) × D


variable (T' : M.ι → Type) (f : ∀ j, T' j → T j)

theorem tail1327 (j : M.ι) (z : T' j × (Λ → alphabet998 M P₀ j)) :
    ∀ (k : Fin (N+1)) (i : D),
    left1324 Q P₀ u M ψ T' (fun j x => p j (f j x)) V k i j z =
      left1324 Q P₀ u M ψ T p V k i j (f j z.1,z.2) := by
  intro k
  induction k using Fin.reverseInduction with
  | last =>
    intro i
    simp only [left1324,raw983,Fin.reverseInduction_last]
    rfl
  | cast k ih =>
    intro i
    simp only [left1324,raw983,Fin.reverseInduction_castSucc]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun d _ => ?_)
    exact congrArg (_ * ·) (ih d)

theorem natural1327 (j : M.ι) :
    row1325 Q P₀ S u M ψ T' (fun j x => p j (f j x)) V j =
      (row1325 Q P₀ S u M ψ T p V j).comap
        (fun z : T' j × (Λ → alphabet998 M P₀ j) => (f j z.1,z.2)) := by
  unfold row1325
  dsimp only
  rw [Body.comap_sum]
  refine sum_congr rfl fun i _ => ?_
  erw [Leg.comap_atSite,finiteComap1166]
  apply congrArg (fun w => (finite991 (M.series.lab j) w (last999 (M.b j.1))).atSite (up (S^2)))
  funext z
  exact congrArg (V 0 i j.1 * ·) (tail1327 Q P₀ u M ψ T p V T' f j z 0 i)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tail1327
#print axioms Erdos366.Skeleton.Neutral.natural1327
