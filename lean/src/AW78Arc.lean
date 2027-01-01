import AV76Tree


namespace Erdos366.RawPacket
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Real

/-- Both endpoints use the same rotation from local slopes to the common frame. -/
def Window (a : ℝ) (J : Sector) : Prop :=
  ∃ θ t : ℝ, arctan J.lo = θ + arctan (t-a) ∧ arctan J.hi = θ + arctan (t+a)

def Centered (a : ℝ) (I : Sector) : Prop := I.lo = -a ∧ I.hi = a

theorem angle_span {a : ℝ} (ha : 0 < a) (hb : a < 1) (t : ℝ) :
    arctan (t+a) - arctan (t-a) ≤ 2 * arctan a := by
  have h₀ : a*a < 1 := by nlinarith
  have h₁ : (t+a) * (-(t-a)) < 1 := by nlinarith [sq_nonneg t]
  rw [sub_eq_add_neg, ← arctan_neg, arctan_add h₁, two_mul, arctan_add h₀]
  apply arctan_mono
  rw [show t+a + -(t-a) = a+a by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith [sq_nonneg t])

theorem centered_mass {a : ℝ} {I : Sector} (hi : Centered a I) :
    I.mass = sin (arctan a) := by
  rw [Sector.mass_eq, ← sin_arctan, ← sin_arctan, hi.1, hi.2, arctan_neg, sin_neg]
  ring

theorem window_mass {a : ℝ} {I J : Sector} (ha : 0 < a) (hb : a < 1)
    (hi : Centered a I) (hj : Window a J) : J.mass ≤ I.mass := by
  obtain ⟨θ,t,hl,hu⟩ := hj
  let d := (arctan J.hi - arctan J.lo) / 2
  have hd : 0 ≤ d := by unfold d; linarith [arctan_mono J.lt.le]
  have hb' : d ≤ arctan a := by unfold d; rw [hl,hu]; linarith [angle_span ha hb t]
  have hm := arctan_lt_pi_div_two a
  have hs : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos])
  have hk := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ d) hm.le hb'
  rw [centered_mass hi,Sector.mass_eq,← sin_arctan,← sin_arctan,sin_sub_sin]
  have hcos := mul_le_of_le_one_right hs (cos_le_one ((arctan J.hi + arctan J.lo)/2))
  unfold d at hcos hk
  linarith

end
end Erdos366.RawPacket
