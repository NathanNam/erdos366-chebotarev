import CO11Gate
namespace Erdos366.LinearGate
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice Erdos366.Projection
open Erdos366.MixedGate Erdos366.RemovalGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open scoped Classical
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u} {β : Type}
    {I J B C : Sector} {r H : ℝ} {t : Tree β Unit}

open Erdos366.ShadowGate

def testTop (G : ℕ) : ℝ := (G:ℝ)^250

theorem test_nonneg (G : ℕ) : 0 ≤ testTop G := by
  unfold testTop
  positivity

/-- Uniform in all trees of the given maximum depth. The threshold 3^D
is deliberately simple and concerns depth alone. -/
theorem deep (D : ℕ) :
    ∀ᶠ G : ℕ in atTop, testTop G ≤ marker G ∧
      ∀ n : ℕ, n ≤ D → testTop G * 3^n < marker G := by
  filter_upwards [eventually_gt_atTop (3^D)] with G hg
  have a : (3:ℝ)^D < G := by exact_mod_cast hg
  have b : (1:ℝ) ≤ G := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := D)).trans a.le
  have g : (0:ℝ) < G := by linarith
  unfold testTop marker
  refine ⟨pow_le_pow_right₀ b (by decide),fun n hn => ?_⟩
  have lt := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn).trans_lt a
  calc
    _ < (G:ℝ)^250 * G := mul_lt_mul_of_pos_left lt (by positivity)
    _ = (G:ℝ)^251 := (pow_succ _ 250).symm
    _ ≤ (G:ℝ)^300 := pow_le_pow_right₀ b (by decide)


end
end Erdos366.LinearGate
