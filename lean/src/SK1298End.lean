import SK1297End
import SK1265End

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

theorem matching1298 (hu : ∀ i, (U i).cut.I = (given1256 Q i).cut.I) :
    mass1297 Q U = mass1178 Q := by
  funext i
  unfold mass1297
  rw [hu]
  rfl

def clean1298 (α δ : ℝ) :=
  load1107 (D:=col1276 Q) (levels1276 Q) (last999 b)
    (fun u => freq1186 (Q.c u)) (fun u => start1162 (Q.c u) S) S b
    (PowerPrice.extend (bundle1279 Q pp P₀ U b) (PowerPrice.wt (initial1263 Q δ S) b) 0)
    (fun _ => 1) α 0

theorem cancel1298 (α δ ε : ℝ) :
    base1297 Q pp P₀ U S α δ ε b + (-ε) • remove1297 Q pp P₀ U α b =
      clean1298 Q pp P₀ U b S α δ := by
  exact clean1173 (D:=col1276 Q) (N:=levels1276 Q) (n:=last999 b)
    (initial1263 Q δ S) (modes1297 Q) (mass1297 Q U) (α+1/2) b ε
    (fun u => freq1186 (Q.c u)) (fun u => start1162 (Q.c u) S) S
    (fee1106 (fun _ => 1) α b) (bundle1279 Q pp P₀ U b)

theorem positions1298 {I : Fin Q.k → Type} (W : ∀ i, Plan692 (I i) (col1276 Q i) (levels1276 Q i))
    (hu : ∀ i, (U i).cut.I = (given1256 Q i).cut.I) (hb : 0 < b)
    (τ : K →+* ℂ) (κ₀ α δ ε H : ℝ) :
    let y := base1297 Q pp P₀ U S α δ ε b
    let s := change1076 W (radius1291 Q pp P₀ U b α τ) (P:=Mark1106 (col1276 Q) (last999 b))
    let e := addFee1158 (D:=col1276 Q) (N:=levels1276 Q) (n:=last999 b)
      (auxPay1173 (ι:=coords1262 Q) (modes1297 Q) (mass1297 Q U)
        (α+1/2) b (bundle1279 Q pp P₀ U b))
    let slot := fun i z => aux1106 (D:=col1276 Q) (n:=last999 b)
      (J:=vars1291 Q pp P₀ U b) (levels1276 Q) (.inl ⟨i,z⟩)
    let scores := scores1263 Q U (arg1178 Q Unit) κ₀ α δ S
    (∀ i z, y (slot i z) = scores none i z / b) ∧
    (∀ i z, state1075 y (s + (b:ℝ) • e) κ₀ b H (some (slot i z)) =
      scores (some τ) i z / b) ∧
    (∀ i z, clean1298 Q pp P₀ U b S α δ (slot i z) = scores none i z / b) := by
  rw [← cancel1298 Q pp P₀ U b S α δ ε]
  unfold base1297 remove1297
  rw [matching1298 Q U hu]
  exact layout1265 Q U (arg1178 Q Unit) κ₀ α δ S τ W (Nat.cast_pos.mpr hb) ε H _
    (fee1106 (fun _ => 1) α b) (fun _ => rfl)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.matching1298
#print axioms Erdos366.Skeleton.Neutral.clean1298
#print axioms Erdos366.Skeleton.Neutral.cancel1298
#print axioms Erdos366.Skeleton.Neutral.positions1298
