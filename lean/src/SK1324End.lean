import SK1323End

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

def inputs1324 :=
  fun (k : Fin N) (i : D) (j : M.ι) (y : T j × (Λ → alphabet998 M P₀ j)) =>
    ψ (signal1162 (Q.c u) (algebraMap K Ω) k i (p j y.1)) +
      letter998 (L:=M) (X:=T) P₀ Ω ψ Λ (k.castSucc,i) false j y

def left1324 :=
  let x := inputs1324 Q P₀ u M ψ T p
  let n₀ := fun i => letter998 (X:=T) P₀ Ω ψ Λ (Fin.last N,i) false
  let R := fun (k : Fin N) (j : M.I) => Matrix.diagonal (fun i => V k.succ i j)
  raw983 (L:=M) x n₀ R

theorem recover1324 (j : M.ι) (i : D) (z : bundle1279 Q pp P₀ U b)
    (y : T j × (Λ → alphabet998 M P₀ j))
    (hp : p j y.1 = project1315 Q pp P₀ U b z)
    (hs : ∀ k q, symbol996 P₀ (M.b j.1) Ω (y.2 (k,q)) =
        symbol996 P₀ b Ω (z.2 u q k)) :
    input1095 (fun k => V k i j.1) (fun k s => ψ ((G b).σ (sample1307 Q pp P₀ U G b u i k s))) z =
      V 0 i j.1 * left1324 Q P₀ u M ψ T p V 0 i j y := by
  let x := inputs1324 Q P₀ u M ψ T p
  let n₀ := fun i => letter998 (X:=T) P₀ Ω ψ Λ (Fin.last N,i) false
  refine diagonal1323 (L:=M) x n₀ V j y i
    (fun k => ψ ((G b).σ (sample1307 Q pp P₀ U G b u i k z))) ?_ ?_
  · intro k
    change ψ ((G b).σ (bare1142 (lift1280 Q pp P₀ U b (G b).ι u) z.1 i k.castSucc +
      word1135 P₀ b (G b).w (z.2 u i k.castSucc))) = _
    erw [bare1142,Fin.lastCases_castSucc,lift1280,direct1189 (G b).ι (G b).σ
      (G b).comp P₀ (G b).w (G b).matchRoot _ (z.2 u i k.castSucc),map_add]
    dsimp only [x,inputs1324,letter998,label997,Bool.false_eq_true,ite_false]
    rw [hp,hs]
    rfl
  · change ψ ((G b).σ (bare1142 (lift1280 Q pp P₀ U b (G b).ι u) z.1 i (Fin.last N) +
      word1135 P₀ b (G b).w (z.2 u i (Fin.last N)))) = _
    erw [bare1142,Fin.lastCases_last,zero_add,
      word1160 (G b).σ P₀ b (G b).w (G b).matchRoot (z.2 u i (Fin.last N))]
    exact congrArg ψ (hs (Fin.last N) i).symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inputs1324
#print axioms Erdos366.Skeleton.Neutral.left1324
#print axioms Erdos366.Skeleton.Neutral.recover1324
