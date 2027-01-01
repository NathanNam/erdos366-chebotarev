import SK1310End
import SK1234End
import SK1264End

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

open Profile Sensor
attribute [local instance] OAI.NumberTheory.Beal.univBose
variable {E₀ : Type} [Field E₀] [CharZero E₀] [IsAlgClosed E₀]
    {ι : K →+* E₀} {sys : Gauss.System ι} (Z : Zoom sys) (v₀ : FinPlace K)

def ordinary1311 {a : ℝ} (M : ScaledModel v κ) (j : M.I) (i : Ordinary1178 Q) :=
  nominal1229 P₀ (M.lab j) (M.b j) S (band1178 Q i)
    (tops1211 (U i).cut (oldTop1256 Q i) off) +
    extra1241 (p:=(U i).cut.parts) P₀ (U i).cut.I (M.b j)
      (up (site1257 Q (a:=a) S 0 i - (a + S)))

def subtraction1311 (M : ScaledModel v κ) (j : M.I) :=
  extra1195 pp S 0 +
  (∑ i, ordinary1311 Q (a:=a) P₀ U S off M j i) +
  ∑ u, deduct1162 (Q.c u) M S P₀ j

theorem cascade1311 (hv : sys.Valid) (hk : 0 < κ)
    (z : ∀ j, sys.Ω v (κ / Z.b j)) (j : Z.I) (u : Fin Q.k) :
    deduct1162 (Q.c u) (Z.coldLab v₀) S P₀ j =
    deduct1162 (Q.c u) (support1234 Z hk z) S P₀ j := by
  have he := UnivBose.μ_eq hv (Z.t_pos j) (div_pos hk (Z.b_pos_real j))
    (Z.cold v₀ j) (z j) ((Z.coldLab v₀).lab j) ((support1234 Z hk z).lab j) rfl rfl
  unfold deduct1162 baseline1038
  erw [he]
  rfl

theorem common1311 (hv : sys.Valid) (hk : 0 < κ)
    (z : ∀ j, sys.Ω v (κ / Z.b j)) (j : Z.I) :
    subtraction1311 Q pp P₀ U S off (Z.coldLab v₀) j =
    subtraction1311 Q pp P₀ U S off (support1234 Z hk z) j := by
  unfold subtraction1311
  refine congrArg₂ (· + ·) (congrArg (extra1195 pp S 0 + ·) ?_) (sum_congr rfl fun i _ => ?_)
  · refine sum_congr rfl fun i _ => ?_
    unfold ordinary1311
    exact congrArg₂ (· + ·) (common1234 Z v₀ hk P₀ S (band1178 Q i)
      (tops1211 (U i).cut (oldTop1256 Q i) off) hv z j) rfl
  · exact cascade1311 Q P₀ S Z v₀ hv hk z j i


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordinary1311
#print axioms Erdos366.Skeleton.Neutral.subtraction1311
#print axioms Erdos366.Skeleton.Neutral.cascade1311
#print axioms Erdos366.Skeleton.Neutral.common1311
