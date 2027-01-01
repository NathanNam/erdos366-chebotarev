import BH79Trim
import BH79Angle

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

variable {R t : ℝ}

def error (R d : ℝ) := 2*slack R d + 72*d

theorem Band.mass (a : Band R d t J) :
    J.mass ≤ (1+slack R d)*halfWidth d :=
  (mass_upper J).trans (by linarith only [a.low,a.high])

theorem sub_coeff (s : Scale R d) (a : Band R d t J)
    (z : Subangle R d B C J g) {k v : ℝ} (hk : 0 ≤ k) (hv : 0 ≤ v) :
    J.mass*k - halfWidth d*(v + error R d*k) ≤ g.ω*(k*(1-10*g.η)-v) := by
  have m : g.ω ≤ halfWidth d := z.mass.trans_le s.masses.2.1
  have p := s.pos
  have q := s.bounds.2.2.2
  have w := s.widths.1
  have l : (1-d-slack R d)*halfWidth d ≤ g.ω := by
    rw [z.mass]
    unfold shareMass core
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) w.le
  have e : J.mass - halfWidth d*error R d ≤ g.ω*(1-10*g.η) := by
    have ha := mul_le_mul z.small m g.omega_pos.le (g.pos.le.trans z.small)
    unfold error
    linarith only [l,ha,a.mass]
  linarith only [mul_le_mul_of_nonneg_right e hk,mul_le_mul_of_nonneg_right m hv]

def amount (R d q h : ℝ) (k : ℕ) :=
  h*halfWidth d*q*(Real.sqrt (k:ℝ) + error R d*(k:ℝ))

/-- A numerical bound for the actual tilted inputs, directly in the
common frame. No price comparison across frames is assumed. -/
theorem gate_loss (sat : Segre.Saturated T) (s : Scale R d) (a : Triple R d t B C J)
    (F : Type) [Field F] [Finite F] (n : ℕ) (hh : 0 ≤ h) :
    loss T F ambient B C J n h ≤ Asymptotic.const u (amount R d (Real.log (Nat.card F)) h (2*n)) := by
  obtain ⟨g,z⟩ := a.subangle s
  obtain ⟨l,r,j⟩ := a.common s
  have f := trimmed_price sat F n (a.separate s) l r j z.frame z.left z.right z.middle hh
  unfold loss amount
  rw [cash,sub_le_comm]
  apply le_trans _ f
  rw [← map_sub,Asymptotic.const_le]
  push_cast
  have hq : 0 ≤ Real.log (Nat.card F) := Real.log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  have e := sub_coeff s a.middle z (by positivity : 0 ≤ 2*(n:ℝ)) (Real.sqrt_nonneg (2*(n:ℝ)))
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg hh hq)]


end
end Erdos366.SiteGate
