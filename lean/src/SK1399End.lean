import SK1398End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Matrix Erdos366.Chain Erdos366.Noise Erdos366.Sim
variable (A : Block1162 T) (v : InfinitePlace K) (σ : K →+* ℂ)

theorem fit1399 (g : Factor) {κ : ℝ} (hk : 0 < κ)
    (hi : Function.Injective (fun i => g.val * (T.band (A.col i)).hi)) :
    feasible918 (fun _ => ()) (fun i => g.val * (T.band (A.col i)).lo)
      (fun i => g.val * (T.band (A.col i)).hi)
      (fun i => A.sector.mass / (g.val * (T.band (A.col i)).lo))
      (fun i => A.sector.mass / (g.val * (T.band (A.col i)).hi))
      (fun x i => σ (arg1162 T (A.col i) x) - A.μ v i)
      (price510 T A κ v σ / (κ * g.val)) := by
  let P := fun i => κ / (T.band (A.col i)).lo
  let R := fun i => κ / (T.band (A.col i)).hi
  let r := A.sector.mass / (κ * g.val)
  have hr : 0 < r := div_pos A.sector.mass_pos (mul_pos hk g.property)
  have hl (i k) (h : (A.link v).L i k ≠ 0) :
      g.val * (T.band (A.col k)).lo ≤ g.val * (T.band (A.col i)).lo := by
    refine mul_le_mul_of_nonneg_left (le_of_not_gt ?_) g.property.le
    exact fun hh => (A.lo v _ _ hh).not_ge (A.lower v _ _ h)
  have hu (i k) (h : (A.link v).U i k ≠ 0) :
      g.val * (T.band (A.col i)).hi ≤ g.val * (T.band (A.col k)).hi := by
    refine mul_le_mul_of_nonneg_left (le_of_not_gt ?_) g.property.le
    exact fun hh => (A.hi v _ _ hh).not_ge ((A.link v).hu _ _ h)
  have h := feasible1398 (A.link v) hr _ _ P R
    (fun x i => σ (arg1162 T (A.col i) x) - A.μ v i) hi
    (fun i => div_pos hk (Band.pos _)) (fun i => div_pos hk (Band.hi_pos _)) hl hu (A.diag v)
  have f (x : ℝ) : r * (κ / x) = A.sector.mass / (g.val * x) := by
    unfold r
    rw [div_mul_div_comm, mul_comm κ g.val, mul_right_comm, mul_div_mul_right _ _ hk.ne']
  have e : (A.link v).e = fun _ => () := Subsingleton.elim _ _
  unfold P R at h
  simp only [e, f] at h
  unfold price510
  dsimp only
  rw [mul_div_right_comm]
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fit1399
