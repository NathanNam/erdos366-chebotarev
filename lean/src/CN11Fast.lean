import CN11Rate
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
open Erdos366.MarkerGate Erdos366.RegisterGate
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.LeafScale
open Erdos366.RemovalGate Erdos366.ShadowGate
variable {β K : Type} [Fintype β] [Fintype K] {G : ℕ}
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

/-- The error after polynomial overhead is smaller than every inverse power.
The exponent may be any real, including a noninteger. -/
theorem fast (A : ℝ) (n : ℕ) :
    ∀ᶠ G : ℕ in atTop, (G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2) ≤ 1/(G:ℝ)^A := by
  obtain ⟨d,hd⟩ := exists_nat_gt A
  have h := (isLittleO_pow_exp_pos_mul_atTop (4*n+d) (show (0:ℝ)<1/2 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with G hg h1
  have hp : (1:ℝ) ≤ G := by exact_mod_cast h1
  have h0 := zero_lt_one.trans_le hp
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h0.le (4*n+d)),
    abs_of_pos (Real.exp_pos _),one_mul,one_div,inv_mul_eq_div] at hg
  have ge : (G:ℝ)^A ≤ (G:ℝ)^d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp hd.le
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) ge)
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact hg

omit [Fintype K] [Fintype β] in
theorem negligible {A : ℝ} {n q : ℕ} (hq : q.Prime) {ω : ℝ} (hw : 0 < ω)
    (he : 0 ≤ ε) {R₀ : K → List (Entry β E)} (growth : Growth n G q ω tag ε R₀)
    (h : (G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2) ≤ 1/(G:ℝ)^A)
    (R : List (Entry β E)) (order : List K) :
    charge q G tag ε R₀ R order ≤ order.length * (batch G:ℝ) * ω / (G:ℝ)^A := by
  rw [div_eq_mul_one_div]
  exact (charge_le hq hw he growth R order).trans (mul_le_mul_of_nonneg_left h (by positivity))

end
end Erdos366.RestoreGate
