import SK395Growth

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


open PowerPrice Sensor
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J I N)
set_option maxHeartbeats 3600000

theorem pulse395 (T b α ε : ℝ) (i : I) (j : Fin (N+1)) :
    modeW291 P b true (sensorW210 P T b α ε) (pulse290 P b i j) =
      loss395 P T i j / b := by
  change (P.score 1 T 0 0 i (j,none)/b -
    Fin.cases (motive:=fun _ => ℝ) 0
      (fun k => P.score 1 T 0 0 i (k.castSucc,none)/b) j) = _
  rw [loss395,sub_div]
  induction j using Fin.cases with
  | zero => rw [Fin.cases_zero,Fin.cases_zero,zero_div]
  | succ j => rw [Fin.cases_succ,Fin.cases_succ]

theorem margin395 [Finite I] (κ M : ℝ) (s : I → Fin (N+1) → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α ε : ℝ, ∀ i : I, ∀ j : Fin (N+1),
      max 0 (κ*M) / b <
        modeW291 P b true (sensorW210 P T b α ε) (pulse290 P b i j) + (κ/b)*s i j := by
  have h : ∀ᶠ T : ℝ in atTop, ∀ i j, max 0 (κ*M) - κ*s i j < loss395 P T i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (high395 P i j).eventually (eventually_gt_atTop _)
  filter_upwards [h] with T hT
  intro b hb α ε i j
  rw [pulse395,div_mul_eq_mul_div,← add_div]
  exact (div_lt_div_iff_of_pos_right hb).mpr (by linarith only [hT i j])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pulse395
#print axioms Erdos366.Skeleton.Neutral.margin395
