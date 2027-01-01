import SK1622Width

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


open Erdos366.UniformStep (grain log_large)
open Real
set_option maxHeartbeats 620000

theorem scales1805 (a c M : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ G : ℕ in atTop, ∀ u : ℝ,
      (a * (log G)^8 ≤ u ∨ a * (G:ℝ)^6 ≤ u) →
      M < u ∧ 2 * (log G)^3 < u ∧ (log G)^3 + M < c * √u := by
  have hs : 0 < c * √a := by positivity
  filter_upwards [log_large 1,log_large M,log_large (3/a),log_large (3/(c*√a)),
    poly1622 1] with G g m h₁ h₂ p
  let x := log G
  change 1 ≤ x at g
  have xp : 0 < x := by linarith
  have xp3 : 0 < x^3 := by positivity
  have h3 : M ≤ x^3 := m.trans (le_self_pow₀ g (by decide : (3:ℕ) ≠ 0))
  have h₈ : x^8 ≤ (G:ℝ)^6 := by
    have h9 : x^9 ≤ (G:ℝ) := by simpa only [one_mul] using p.2
    exact (pow_le_pow_right₀ g (show 8 ≤ 9 by decide)).trans
      (h9.trans (le_self_pow₀ p.1 (by decide : (6:ℕ) ≠ 0)))
  intro u hu
  have hu' : a*x^8 ≤ u := hu.elim id (fun H => (mul_le_mul_of_nonneg_left h₈ ha.le).trans H)
  have hbig : 3*x^3 ≤ u := by
    have ax : 3 ≤ a * x := by rw [mul_comm]; exact (div_le_iff₀ ha).mp h₁
    exact (mul_le_mul_of_nonneg_right ax xp3.le).trans (calc
      _ = a*x^4 := by ring
      _ ≤ a*x^8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g (by decide)) ha.le
      _ ≤ u := hu')
  have hrad : √a*x^4 ≤ √u := by
    have hx := sqrt_le_sqrt hu'
    rw [Real.sqrt_mul ha.le, show x^8 = (x^4)^2 by ring,
      Real.sqrt_sq (by positivity : 0 ≤ x^4)] at hx
    exact hx
  have cx : 3 ≤ c * √a * x := by rw [mul_comm]; exact (div_le_iff₀ hs).mp h₂
  have hbig' : 3*x^3 ≤ c*√u := by
    calc
      _ ≤ c*√a*x*x^3 := mul_le_mul_of_nonneg_right cx xp3.le
      _ = c*(√a*x^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrad hc.le
  change M < u ∧ 2*x^3 < u ∧ x^3 + M < c * √u
  exact ⟨by linarith,by linarith,by linarith⟩

theorem margin1805 (a c C ρ : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hC : 0 < C) (hρ : 0 < ρ) :
    ∀ᶠ G : ℕ in atTop, ∀ u : ℝ,
      (a * (log G)^8 ≤ u ∨ a * (G:ℝ)^6 ≤ u) →
      C * (exp u * exp (-c * √u)) < ρ * (exp u * (exp (grain G) - 1)) := by
  filter_upwards [scales1805 a c (log (C/ρ)) ha hc] with G hg
  intro u hu
  have h := (hg u hu).2.2
  have hsmall : C/ρ * exp (-c * √u) < grain G := by
    rw [← exp_log (div_pos hC hρ), ← exp_add,grain,exp_lt_exp]
    linarith
  have ha' : C * exp (-c * √u) < ρ * (exp (grain G)-1) := by
    have hle : grain G ≤ exp (grain G) - 1 := by linarith [add_one_le_exp (grain G)]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hρ] at hsmall
    rw [mul_comm ρ]
    exact hsmall.trans_le (mul_le_mul_of_nonneg_right hle hρ.le)
  rw [mul_left_comm C,mul_left_comm ρ]
  exact mul_lt_mul_of_pos_left ha' (exp_pos _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scales1805
#print axioms Erdos366.Skeleton.Neutral.margin1805
