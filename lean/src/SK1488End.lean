import SK1487End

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


open scoped BigOperators
open Finset Erdos366.Register
set_option maxHeartbeats 4200000
set_option maxRecDepth 31000
variable {K D : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype D] (g : D → Gal(K/ℚ))

def width1488 (J : D → ℝ × ℝ) := ∑ i, ((J i).2-(J i).1)

def cross1488 (φ : K →+* ℂ) (J : D → ℝ × ℝ) (i j : D) :=
  if i = j then (0:ℝ) else if g i = g j then rawBetween (J i) (J j)
    else if g i = partner φ (g j) then rawBetween (J i) (rev871 (J j)) else 0

def interaction1488 (J : D → ℝ × ℝ) :=
  𝔼 φ : K →+* ℂ, ((∑ i, rawOne (J i)) - (∑ i, ∑ j, cross1488 g φ J i j)/2)/2

theorem physical1488 (B : D → Band) (κ : ℝ) :
    width1488 (fun i => endpoints837 κ (B i)) = mass843 B κ ∧
    interaction1488 g (fun i => endpoints837 κ (B i)) = arch1473 g B κ := ⟨rfl,rfl⟩

theorem width_cont1488 : Continuous (width1488 (D:=D)) := by
  unfold width1488
  fun_prop

omit [Fintype D] in
theorem kernel1488 (φ : K →+* ℂ) (i j : D) :
    Continuous (fun J => cross1488 g φ J i j) := by
  have ev (a : D) : Continuous (fun J : D → ℝ × ℝ => J a) := continuous_apply a
  unfold cross1488
  by_cases h₀ : i = j
  · simp only [ite_eq_left h₀]; exact continuous_const
  simp only [ite_eq_right h₀]
  by_cases h₁ : g i = g j
  · simp only [ite_eq_left h₁]
    exact between865.comp ((ev i).prodMk (ev j))
  simp only [ite_eq_right h₁]
  by_cases h₂ : g i = partner φ (g j)
  · simp only [ite_eq_left h₂]
    have h : Continuous rev871 := by unfold rev871; fun_prop
    exact between865.comp ((ev i).prodMk (h.comp (ev j)))
  simp only [ite_eq_right h₂]
  exact continuous_const

theorem continuous1488 : Continuous (interaction1488 g) := by
  unfold interaction1488
  simp only [expect_eq_sum_div_card]
  apply Continuous.div_const
  refine continuous_finsetSum _ fun φ _ => ?_
  apply Continuous.div_const
  exact (continuous_finsetSum _ fun i _ => one865.comp (continuous_apply i)).sub
    ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      kernel1488 g φ i j).div_const _)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.width1488
#print axioms Erdos366.Skeleton.Neutral.cross1488
#print axioms Erdos366.Skeleton.Neutral.interaction1488
#print axioms Erdos366.Skeleton.Neutral.physical1488
#print axioms Erdos366.Skeleton.Neutral.width_cont1488
#print axioms Erdos366.Skeleton.Neutral.kernel1488
#print axioms Erdos366.Skeleton.Neutral.continuous1488
