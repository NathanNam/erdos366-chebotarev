import CN11Support
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

variable {s : Finset Gal(E/ℚ)} {m : Multiplier E} {G : ℕ} {M : ℝ}

/-- Uniform upper bound before clipping the top at zero. -/
def slack (G q : ℕ) := Real.exp (-(G:ℝ)/2) * Real.log q

theorem slack_nonneg (G : ℕ) {q : ℕ} (hq : q.Prime) : 0 ≤ slack G q :=
  mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by exact_mod_cast hq.one_le))

theorem ratio (hk : κ = M * Real.exp ((G:ℝ)/2))
    {r : ℝ} (hr : M * Real.exp G ≤ r) : κ ≤ Real.exp (-(G:ℝ)/2) * r := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)
  rw [hk,mul_left_comm,← Real.exp_add]
  ring_nf

theorem slope (sp : Split E p) (gen : Generates (over v) s m)
    (hm : 0 < M) (hk : κ = M * Real.exp ((G:ℝ)/2))
    (g : Gal(E/ℚ)) {r : ℝ} (hr : M * Real.exp G ≤ r) :
    κ * -Real.log (v.abv (RingOfIntegers.mapRingHom g.toRingHom m.value : E)) / r ≤
      if g ∈ s then slack G p else 0 := by
  have pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  rw [log_exact sp gen]
  split
  · rw [div_le_iff₀ pos,slack,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (ratio hk hr)
      (Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le))
  · simp

end
end Erdos366.RestoreGate
