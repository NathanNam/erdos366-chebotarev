import SK663End
import SK385End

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


open Finset PowerPrice WindowPrice
variable {I D K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (C : D → ℝ) (r : D → Fin (N+1) → ℝ)
set_option maxHeartbeats 3800000

def amplitudes691 (i : D) (j : Fin (N+1)) : ℝ :=
  Real.exp (C i - before385 (r i) j)

theorem reproduce691 : targets384 C (amplitudes691 C r) 1 = r := by
  funext i j
  induction j using Fin.cases with
  | zero => simp [targets384,amplitudes691,first385]
  | succ j =>
    simp only [targets384,Fin.cases_succ,Pi.one_apply,mul_one,amplitudes691,
      Real.log_exp,next385]
    ring

theorem path691 (b : ℝ) (i : D) (j : Fin (N+1)) :
    ∑ l ∈ route290 P b (.inl ⟨i,j,none⟩), shift384 P b C (amplitudes691 C r) 1 l =
      before385 (r i) j := by
  rw [path385,reproduce691]

variable [Fintype D]

def debit691 : ℝ := ∑ i, ∑ j : Fin (N+1),
  P.weight i * Sensor.ratio (P.base i) ^ j.val * r i j

theorem price691 [NumberField K] (v : FinPlace K) (κ : ℝ) :
    P.correction v 0 (fun i j => κ * before385 (r i) j) = κ * debit691 P r := by
  rw [Mux.correction,debit691,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← geometric385]
  simp only [Win.slope,zero_mul,add_zero]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq D] {bs : List (Erdos366.Chain.Link I D)} {e : D → I}
    (hb : Function.Bijective (Erdos366.Affine.label bs e))

def track691 (bs : List (Erdos366.Chain.Link I D)) (e : D → I) (ρ : I → ℝ)
    (i : D) : Fin (bs.length+1) → ℝ :=
  Fin.cases (ρ (e i)) (fun j => ρ ((bs.get j).e i))

theorem radii691 (ρ : I → ℝ) :
    radii663 hb C (amplitudes691 C (track691 bs e ρ)) 1 = ρ := by
  funext j
  obtain ⟨q,rfl⟩ := hb.surjective j
  simp only [radii663,reproduce691,label662]
  rcases q with i | ⟨j,i⟩
  · rfl
  · simp [track691,Erdos366.Affine.label]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.amplitudes691
#print axioms Erdos366.Skeleton.Neutral.reproduce691
#print axioms Erdos366.Skeleton.Neutral.path691
#print axioms Erdos366.Skeleton.Neutral.debit691
#print axioms Erdos366.Skeleton.Neutral.price691
#print axioms Erdos366.Skeleton.Neutral.track691
#print axioms Erdos366.Skeleton.Neutral.radii691
