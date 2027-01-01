import CM11Pool
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

open Erdos366.ShadowGate Erdos366.RegisterGate

/-- The small-height inequality at the prescribed intermediate scale
is uniform in the rational prime, including 2. -/
theorem early :
    ∀ᶠ G : ℕ in atTop, ∀ (q : ℕ), q.Prime → ∀ M : ℝ, 0 < M →
    M * marker G < M * Real.exp ((G:ℝ)/2) * Real.log q := by
  have pos : 0 < Real.log (2:ℝ) / 2 := by have := Real.log_pos (show (1:ℝ)<2 by norm_num); linarith
  have h := (isLittleO_pow_exp_pos_mul_atTop 300 (show (0:ℝ)<1/2 by norm_num)).bound pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with G hg
  intro q hq M hm
  have nn : 0 ≤ (G:ℝ)^300 := by positivity
  simp only [Real.norm_eq_abs,abs_of_nonneg nn,abs_of_pos (Real.exp_pos _),
    one_div, inv_mul_eq_div] at hg
  have lq : Real.log (2:ℝ) ≤ Real.log q :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq.two_le)
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ hm
  unfold marker
  apply lt_of_le_of_lt hg
  rw [mul_comm]
  exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)

/-- Period condition in log coordinates. It concerns the union of
the actual enlarged bands for this leaf and automorphism. -/
def LogPeriod {β : Type} (q : ℕ) (s : Finset (Entry β E)) (c : β → ℝ) (ε : ℝ) :=
  ∀ y : ℝ, ∃ n : ℤ, y + n * Real.log q ∈ Real.log '' pooled s c ε

theorem to_cover {β : Type} {q : ℕ} (hq : q.Prime)
    {s : Finset (Entry β E)} {c : β → ℝ} {ε : ℝ} (hc : ∀ l, 0 < c l)
    (per : LogPeriod q s c ε) : Covers q (pooled s c ε) := by
  intro r hr
  obtain ⟨n,x,hx,eq⟩ := per (Real.log r)
  obtain ⟨a,ha,sub⟩ := (pooled_ok hc ε s).lower
  have hxp := ha.trans_le (sub hx : a ≤ x)
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  refine ⟨n,?_⟩
  have he : (q:ℝ)^n*r = x := by
    apply Real.log_injOn_pos (mul_pos (zpow_pos hp _) hr) hxp
    rw [Real.log_mul (zpow_pos hp _).ne' hr.ne',Real.log_zpow,eq,add_comm]
  rwa [he]

end
end Erdos366.SplitDigits
