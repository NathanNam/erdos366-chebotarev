import SK1295End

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

theorem rows1296 (hx : ∀ i z, ((U i).x z:K)/((U i).d:K) =
      arg1162 (A i.1.1) i.1.2 z) :
    ∃ Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q),
      (∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j)) ∧
      (∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι) := by
  choose Y he hc using fun j =>
    supply1294 Q pp P₀ U j (G j).w (G j).ι hx (G j).hw
  exact ⟨Y,he,hc⟩

abbrev sumTrial1296 (β : ℝ) (j : ℕ) (hj : 0 < j)
    (hs : j^2 ≤ Nat.card (bundle1279 Q pp P₀ U j))
    (hv : (installedView1278 Q pp U (letters996 P₀ j) S off β).Separates) :=
  raw1172 (Y j) j hj hs (installedView1278 Q pp U (letters996 P₀ j) S off β)
    hv (position1275 Q (a:=a) S 0)

include he hc in
theorem unique1296 (β : ℝ) (j : ℕ) (hj : 0 < j)
    (hs : j^2 ≤ Nat.card (bundle1279 Q pp P₀ U j))
    (hv : (installedView1278 Q pp U (letters996 P₀ j) S off β).Separates)
    (T : Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q))
    (hT : T.env = env1276 Q pp U (letters996 P₀ j))
    (ht : T.coeff = array1279 Q pp P₀ U j (G j).w (G j).ι) :
    raw1172 T j hj hs (installedView1278 Q pp U (letters996 P₀ j) S off β) hv
      (position1275 Q (a:=a) S 0) = sumTrial1296 Q pp P₀ U S off G Y β j hj hs hv :=
  same1294 j T (Y j) (hT.trans (he j).symm) (ht.trans (hc j).symm) hj hs _ hv _

theorem allIntegral1296 (j : ℕ) (u : Fin Q.k) (s : orig1270 Q pp P₀ U j)
    (k : Fin (levels1276 Q u)) (i : col1276 Q u) :
    IsIntegral ℤ (lift1280 Q pp P₀ U j (G j).ι u s k i) :=
  integral1285 Q pp (G j).ι u s.1 k i

theorem separated1296 (β : ℝ) (j : ℕ) :
    (installedView1278 Q pp U (letters996 P₀ j) S off β).Separates := by
  apply (separates1277 Q pp U (letters996 P₀ j) S off).mono
  exact (le_sup_left.trans le_sup_left).trans le_sup_left


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rows1296
#print axioms Erdos366.Skeleton.Neutral.sumTrial1296
#print axioms Erdos366.Skeleton.Neutral.unique1296
#print axioms Erdos366.Skeleton.Neutral.allIntegral1296
#print axioms Erdos366.Skeleton.Neutral.separated1296
