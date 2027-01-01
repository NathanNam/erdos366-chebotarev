import FitLimits
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}


def FlagFormula : Prop :=
  ∀ (f : Fontaine93.Flag) (i : Fin (n+1)),
    let z := targetPeak d none (flagRow f i)
      (fun w => ∀ j : Fin (n+1), i < j → (∑ k, flagRow f j k * w k) = 0)
    0 < z ∧ Real.log z = gs n (flagHeight f) i.val

theorem flag_limit (hh : FlagFormula d) (h : UniformMetric d g)
    (f : Fontaine93.Flag) (i : Fin (n+1)) :
    Tendsto (fun t : ℕ => flagLog d (g t) f i + Real.log t) atTop
      (𝓝 (gs n (flagHeight f) i.val)) := by
  rw [← (hh f i).2]
  refine gs_limit d h none (flagRow f i) _ ?_ ?_ (hh f i).1
  · simp
  · intro c w hw j hj
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (flagRow f j _) c, ← Finset.mul_sum, hw j hj, mul_zero]

theorem cancel_shift (u x : ℝ) (n : ℕ) :
    ∑ i : Fin (n+1), u * ((i.val:ℝ)-n/2) * x = 0 := by
  let f (i : ℕ) := u * ((i:ℝ)-n/2) * x
  have hr : (∑ i ∈ range (n+1), f (n-i)) = ∑ i ∈ range (n+1), f i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect f (n+1)
  have hz : (∑ i ∈ range (n+1), f (n-i)) + (∑ i ∈ range (n+1), f i) = 0 := by
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    dsimp [f]
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
    ring
  change (∑ i : Fin (n+1), f i.val) = 0
  rw [Fin.sum_univ_eq_sum_range]
  linarith

theorem flags_one (hh : FlagFormula d) (h : UniformMetric d g)
    (f : Fontaine93.Flag) (u : ℝ) :
    Tendsto (fun t : ℕ => ∑ i : Fin (n+1), u * ((i.val:ℝ)-n/2) * flagLog d (g t) f i)
      atTop (𝓝 (flagSum n u (flagHeight f))) := by
  have l := tendsto_finsetSum univ fun (i : Fin (n+1)) _ =>
    (flag_limit d hh h f i).const_mul (u * ((i.val:ℝ)-n/2))
  unfold flagSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [mul_add, sum_add_distrib, cancel_shift, add_zero] at l
  exact l

end
end Erdos366.GraphFit
