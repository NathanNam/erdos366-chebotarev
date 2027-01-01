import BH79Scale

namespace Erdos366.SiteGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.GateExpansion Erdos366.BaseChange
open Erdos366.FreshGate Erdos366.ReplaceGate
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}

open Real
variable {R t z : ℝ}

def turn (t z : ℝ) := (t+z)/(1-t*z)

theorem Scale.product (s : Scale R d) (ht : |t| ≤ R*d) (hz : |z| ≤ 2*d) :
    |t*z| ≤ 2*R*d^2 ∧ 2*R*d^2 ≤ 1/2 := by
  have hp := s.pos
  have r := s.two
  rw [abs_mul]
  exact ⟨(mul_le_mul ht hz (abs_nonneg _) (by positivity)).trans_eq (by ring),
    by nlinarith [mul_le_mul_of_nonneg_right (s.bounds.2.1.trans s.tiny) hp.le,s.bounds.2.2.1]⟩

theorem Scale.turn_error (s : Scale R d) (ht : |t| ≤ R*d) (hz : |z| ≤ 2*d) :
    |turn t z - (t+z)| ≤ slack R d * halfWidth d / 4 := by
  have hp := s.pos
  have r := s.two
  obtain ⟨p,b⟩ := s.product ht hz
  have k : 1/2 ≤ 1-t*z := by linarith [(abs_le.mp p).2]
  have a : 0 < 1-t*z := by linarith
  have sz : |t+z| ≤ 2*R*d := by
    apply (abs_add_le t z).trans
    nlinarith
  have e : turn t z - (t+z) = ((t+z)*(t*z))/(1-t*z) := by
    unfold turn
    field_simp
    ring
  rw [e,abs_div,abs_of_pos a,abs_mul]
  calc
    _ ≤ (2*R*d * (2*R*d^2))/(1/2) :=
      div_le_div₀ (by positivity) (mul_le_mul sz p (abs_nonneg _) (by positivity)) (by norm_num) k
    _ = _ := by unfold slack halfWidth; ring

theorem Scale.turn_angle (s : Scale R d) (ht : |t| ≤ R*d) (hz : |z| ≤ 2*d) :
    arctan (turn t z) = arctan t + arctan z := by
  obtain ⟨p,q⟩ := s.product ht hz
  exact (arctan_add (by linarith [(abs_le.mp p).2] : t*z < 1)).symm


end
end Erdos366.SiteGate
