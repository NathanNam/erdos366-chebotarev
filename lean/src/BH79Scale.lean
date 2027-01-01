import BG79Finish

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

variable {R : ℝ}

def slack (R d : ℝ) := 64 * R^2 * d
def halfWidth (d : ℝ) := d^2/2
def core (R d : ℝ) := (1-slack R d)*halfWidth d
def shareMass (R d : ℝ) := (1-d)*core R d

structure Scale (R d : ℝ) : Prop where
  two : 2 ≤ R
  pos : 0 < d
  tiny : slack R d ≤ 1/100

theorem Scale.bounds (s : Scale R d) :
    4*d ≤ slack R d ∧ R*d ≤ slack R d ∧ d ≤ 1/100 ∧ 0 < slack R d := by
  have p := s.pos
  have a := s.two
  have x : 4*d ≤ slack R d := mul_le_mul_of_nonneg_right (by nlinarith) p.le
  exact ⟨x,mul_le_mul_of_nonneg_right (by nlinarith) p.le,
    by linarith [s.tiny], by linarith⟩

theorem Scale.widths (s : Scale R d) :
    0 < halfWidth d ∧ halfWidth d ≤ d/100 ∧
    0 < core R d ∧ core R d ≤ halfWidth d := by
  obtain ⟨a,b,e,p⟩ := s.bounds
  have h := s.pos
  have w : 0 < halfWidth d := by unfold halfWidth; positivity
  have m := s.tiny
  exact ⟨w, by unfold halfWidth; nlinarith, mul_pos (by linarith) w,
    mul_le_of_le_one_left w.le (by linarith)⟩

theorem Scale.masses (s : Scale R d) :
    d^2/4 ≤ shareMass R d ∧ shareMass R d ≤ halfWidth d ∧ 0 < shareMass R d := by
  obtain ⟨w,l,a,b⟩ := s.widths
  have hp := s.pos
  have e := s.bounds.2.2.1
  have m := s.tiny
  have k : 1/2 ≤ (1-d)*(1-slack R d) := by nlinarith [s.bounds.2.2.2]
  refine ⟨?_, (mul_le_of_le_one_left a.le (by linarith)).trans b,
    mul_pos (by linarith) a⟩
  unfold shareMass core
  rw [← mul_assoc]
  exact le_trans (by unfold halfWidth; linarith : d^2/4 ≤ 1/2*halfWidth d)
    (mul_le_mul_of_nonneg_right k w.le)

theorem Scale.wide (s : Scale R d) :
    core R d < (1+d)*core R d ∧ (1+d)*core R d ≤ d^2 := by
  obtain ⟨w,l,a,b⟩ := s.widths
  have e := s.bounds.2.2.1
  have p := s.pos
  change core R d ≤ d^2/2 at b
  constructor <;> nlinarith


end
end Erdos366.SiteGate
