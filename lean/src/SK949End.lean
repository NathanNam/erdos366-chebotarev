import SK948End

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


open Real Sensor Profile
variable {D : Type} [Fintype D] {N : ℕ}
  (l w : Fin (N+1) → D → ℝ) (h : Fin N → D → ℝ)
  (a : Fin (N+1) → ℝ) (R r₀ H : ℝ)
set_option maxHeartbeats 6000000
set_option maxRecDepth 33000

def lower949 : Fin (N+1) → D → ℝ → ℝ :=
  Fin.lastCases (motive:=fun _ => D → ℝ → ℝ)
    (fun _ => rise 0 (a (Fin.last N)) (Set.Ici r₀))
    (fun j => supplied939 (l j.castSucc) (l j.succ) (h j) (w j.succ)
      R r₀ (a j.castSucc) (a j.succ))

def target949 : Fin (N+1) → D → ℝ → ℝ :=
  Fin.cases (motive:=fun _ => D → ℝ → ℝ) (fun _ => rise 0 H (Set.Ici r₀))
    (fun j => low936 (l j.succ) R r₀ (a j.castSucc))

theorem ray949 (h₀ : 0 < r₀) : Radial 0 (rise 0 H (Set.Ici r₀)) := by
  apply radial_rise _ _ measurableSet_Ici
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h₀)] with r e
  exact not_le.mpr e

theorem profiles949 (hr : 0 < R) (h₀ : 0 < r₀) (ha : ∀ j, 0 ≤ a j)
    (hl : ∀ j i, r₀ ≤ l j i) :
    (∀ j i, Radial 0 (lower949 l w h a R r₀ j i)) ∧
    (∀ j i, Radial 0 (target949 l a R r₀ H j i)) ∧
    ∀ j i r, r₀ ≤ r → a j ≤ lower949 l w h a R r₀ j i r := by
  refine ⟨?_,?_,?_⟩
  · intro j i
    unfold lower949
    cases j using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ray949 _ _ h₀
    | cast j =>
      rw [Fin.lastCases_castSucc]
      exact radial939 _ _ _ _ hr h₀ (ha _) (hl _) i
  · intro j i
    unfold target949
    cases j using Fin.cases with
    | zero => exact ray949 _ _ h₀
    | succ j =>
      rw [Fin.cases_succ]
      exact radial936 _ hr h₀ (ha _) i
  intro j i r he
  unfold lower949
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last,rise,ite_eq_left (show r ∈ Set.Ici r₀ from he)]
    exact le_max_right ..
  | cast j =>
    rw [Fin.lastCases_castSucc,supplied939,low936,ite_eq_left he]
    exact le_max_of_le_left (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hr.le (rankBounds933 _ i).1) (h₀.le.trans he)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower949
#print axioms Erdos366.Skeleton.Neutral.target949
#print axioms Erdos366.Skeleton.Neutral.ray949
#print axioms Erdos366.Skeleton.Neutral.profiles949
