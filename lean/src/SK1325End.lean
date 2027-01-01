import SK1324End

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


def row1325 (j : M.ι) :=
  let r := left1324 Q P₀ u M ψ T p V
  ∑ i : D, (finite991 (M.series.lab j) (fun y => V 0 i j.1 * r 0 i j y)
      (last999 (M.b j.1))).atSite (up (S^2))

theorem match1325 (j : M.ι)
    (y : bundle1279 Q pp P₀ U b → T j × (Λ → alphabet998 M P₀ j))
    (hp : ∀ z, p j (y z).1 = project1315 Q pp P₀ U b z)
    (hs : ∀ z k q, symbol996 P₀ (M.b j.1) Ω ((y z).2 (k,q)) =
        symbol996 P₀ b Ω (z.2 u q k)) (hb : M.b j.1 = (b:ℝ)) :
    (∑ i : D, (finite991 (M.series.lab j)
      (input1095 (fun k => V k i j.1) (fun k s => ψ ((G b).σ (sample1307 Q pp P₀ U G b u i k s))))
      (last999 b)).atSite (up (S^2))) =
    (row1325 Q P₀ S u M ψ T p V j).comap y := by
  unfold row1325
  dsimp only
  rw [Body.comap_sum]
  refine sum_congr rfl fun i _ => ?_
  erw [Leg.comap_atSite,finiteComap1166,hb]
  apply congrArg (fun w => (finite991 (M.series.lab j) w (last999 b)).atSite (up (S^2)))
  funext z
  exact recover1324 Q pp P₀ U b G u M ψ T p V j i z (y z) (hp z) (hs z)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.row1325
#print axioms Erdos366.Skeleton.Neutral.match1325
