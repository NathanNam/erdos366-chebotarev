import SK1160Install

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


open Erdos366.Noise Gauss Finset PowerPrice
set_option maxHeartbeats 3800000
set_option maxRecDepth 75000
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {U : ℕ → Type} {Λ : Type} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] [Fintype Λ]
    {D : Λ → Type} [∀ a, Fintype (D a)] (N : Λ → ℕ) (P : Finset Nat.Primes)
    {F : ℕ → Type} [∀ j, Field (F j)] (σ : ∀ j, F j →+* K)
    (f : ∀ j a, U j → Fin (N a) → D a → F j)
    (hf : ∀ j a s k i, IsIntegral ℤ (f j a s k i))

def bare1170 (j : ℕ) (a : Λ) (i : D a) (k : Fin (N a+1))
    (u : Space1149 (U j) D N P j) :=
  σ j (bare1142 (f j a) u.1 i k)

def noise1170 (U : ℕ → Type) (D : Λ → Type) (j : ℕ) (a : Λ) (i : D a) (k : Fin (N a+1))
    (u : Space1149 (U j) D N P j) := u.2 a i k

omit [CharZero K] [IsAlgClosed K] [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] [Fintype Λ] [∀ a, Fintype (D a)] in
include hf in
theorem integral1170 : ∀ j a i k u, IsIntegral ℤ (bare1170 N P σ f j a i k u) := by
  intro j a i k u
  apply IsIntegral.map (σ j).toIntAlgHom
  cases k using Fin.lastCases
  · rw [bare1142,Fin.lastCases_last]
    exact isIntegral_zero
  rw [bare1142,Fin.lastCases_castSucc]
  exact hf _ _ _ _ _

variable (w : ∀ j : ℕ, P → F j)
    (hw : ∀ j (p : P), IsPrimitiveRoot (w j p) (gridSize j p.val - 1))
    (hs : ∀ j (p : P), σ j (w j p) = Seed.root K p.val (index995 p.val j))

omit [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] [Fintype Λ] [∀ a, Fintype (D a)] in
include hs in
theorem letters1170 (b : ℕ) :
    (fun a i k u => σ b (samples1143 (f b) (word1135 P b (w b)) a i k u)) =
      mixed1109 (fun k : ℕ => (k:ℝ)) N P (bare1170 N P σ f) (noise1170 N P U D) b := by
  funext a i k u
  simp only [samples1143,filled1142,map_add,word1160 (σ b) P b (w b) (hs b)]
  rfl

include hf hw hs in
theorem physical1170 {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (b : ℕ) (hb : 0 < b) (hsize : b^2 ≤ Nat.card (Space1149 (U b) D N P b))
    (R : Rig (F b) (Space1149 (U b) D N P b) ι) (S : ℝ) :
    extend197 (σ b) (joint1106 N (cut1158 R b hb hsize)
      (samples1143 (f b) (word1135 P b (w b))) (last999 b) (S^2)
      (integral1145 P b (w b) (hw b) (f b) (hf b))) =
    joint1106 N (cut1158 (mapped332 R (σ b)) b hb hsize)
      (mixed1109 (fun k : ℕ => (k:ℝ)) N P (bare1170 N P σ f) (noise1170 N P U D) b)
      (last999 b) (S^2)
      (letters1109 (fun k : ℕ => (k:ℝ)) N P (bare1170 N P σ f) (noise1170 N P U D)
        (integral1170 N P σ f hf) b) := by
  rw [joint1160,cut1160]
  congr 1
  exact letters1170 N P σ f w hs b


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bare1170
#print axioms Erdos366.Skeleton.Neutral.noise1170
#print axioms Erdos366.Skeleton.Neutral.integral1170
#print axioms Erdos366.Skeleton.Neutral.letters1170
#print axioms Erdos366.Skeleton.Neutral.physical1170
