import SK1172End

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


section
open Gauss Finset PowerPrice
set_option maxHeartbeats 2600000
set_option maxRecDepth 58000
variable {K B X ν J : Type} [Field K] [Field B] (σ : K →+* B)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (T : Trial K J X) (r : ∀ a, D a → Fin (N a+1) → X → K)
    (n : ℕ) (H : ℝ)

theorem cut1173 {ι : J → Type} [Fintype J] [∀ i, Fintype (ι i)] [Fintype X] [Nonempty X]
    (R : Rig K X ι) (b : ℕ) (hb : 0 < b) (hsize : b^2 ≤ Nat.card X)
    (V : OAI.NumberTheory.ExtendedRiemannHypothesis.View Plane X) (hV : V.Separates) (site : J → Plane) :
    extend197 σ (raw1172 R b hb hsize V hV site) = raw1172 (mapped332 R σ) b hb hsize V hV site := by
  unfold extend197 raw1172 cut1158
  congr 1
  funext s k x
  simp only [Rig.trial,map_mul,map_pow,Rig.signal,map_sum,sig,MvPolynomial.map_X,
    MvPolynomial.map_C,mapped332]
  unfold PowerPrice.mark
  split <;> simp
end

section
open Erdos366.Noise Gauss Finset PowerPrice
set_option maxHeartbeats 3800000
set_option maxRecDepth 75000
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {U : ℕ → Type} {Λ : Type} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] [Fintype Λ]
    {D : Λ → Type} [∀ a, Fintype (D a)] (N : Λ → ℕ) (P : Finset Nat.Primes)
    {F : ℕ → Type} [∀ j, Field (F j)] (σ : ∀ j, F j →+* K)
    (f : ∀ j a, U j → Fin (N a) → D a → F j)
    (hf : ∀ j a s k i, IsIntegral ℤ (f j a s k i))

variable (w : ∀ j : ℕ, P → F j)
    (hw : ∀ j (p : P), IsPrimitiveRoot (w j p) (gridSize j p.val - 1))
    (hs : ∀ j (p : P), σ j (w j p) = Seed.root K p.val (index995 p.val j))

include hf hw hs in
theorem physical1173 {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (b : ℕ) (hb : 0 < b) (hsize : b^2 ≤ Nat.card (Space1149 (U b) D N P b))
    (R : Rig (F b) (Space1149 (U b) D N P b) ι) (S : ℝ)
    (V : OAI.NumberTheory.ExtendedRiemannHypothesis.View Plane (Space1149 (U b) D N P b))
    (hV : V.Separates) (site : J → Plane) :
    extend197 (σ b) (joint1106 N (raw1172 R b hb hsize V hV site)
      (samples1143 (f b) (word1135 P b (w b))) (last999 b) (S^2)
      (integral1145 P b (w b) (hw b) (f b) (hf b))) =
    joint1106 N (raw1172 (mapped332 R (σ b)) b hb hsize V hV site)
      (mixed1109 (fun k : ℕ => (k:ℝ)) N P (bare1170 N P σ f) (noise1170 N P U D) b)
      (last999 b) (S^2)
      (letters1109 (fun k : ℕ => (k:ℝ)) N P (bare1170 N P σ f) (noise1170 N P U D)
        (integral1170 N P σ f hf) b) := by
  rw [joint1160,cut1173]
  congr 1
  exact letters1170 N P σ f w hs b
end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cut1173
#print axioms Erdos366.Skeleton.Neutral.physical1173
