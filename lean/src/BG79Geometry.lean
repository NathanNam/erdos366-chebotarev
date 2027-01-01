import BG79Step

namespace Erdos366.ReplaceGate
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
open Erdos366.TapPrice Erdos366.GateExpansion
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.GateHeat
variable {F : Type} [Field F] [Finite F] {n : ℕ} {g : Angle} {d : ℝ}

theorem separated {d b : ℝ} (hd : 0 < d) (small : d ≤ 1/100) (p : 0 < b)
    (hb : b ≤ d^2/2) (e : Fits d (strip 0 b p) g) :
    Erdos366.Nested.Shares g.left g.right (strip 0 b p) := by
  refine ⟨?_,?_,?_⟩
  · rw [e.left_hi]
    simp only [strip]
    nlinarith
  · rw [e.right_lo]
    simp only [strip]
    nlinarith
  intro x hx y hy z hz
  rw [Sector.mem_iff,e.left_lo,e.left_hi] at hx
  rw [Sector.mem_iff,e.right_lo,e.right_hi] at hz
  change 0-b ≤ y ∧ y ≤ 0+b at hy
  have pos : 0 < z-x := by nlinarith
  rw [le_div_iff₀ pos,le_div_iff₀ pos]
  constructor <;> nlinarith

theorem layouts {d : ℝ} (hd : 0 < d) (small : d ≤ 1/100) (r : Bool) :
    let b := if r then d^2/2 else radius d
    ∃ (p : 0 < b) (g : Angle), Fits d (strip 0 b p) g ∧
      Erdos366.Nested.Shares g.left g.right (strip 0 b p) := by
  obtain ⟨p,g,e⟩ := local_cases hd small r
  refine ⟨p,g,e,separated hd small p ?_ e⟩
  cases r
  · exact (bisect (d := d) (w := d^2/2) (by positivity) (by nlinarith)).2.1
  · exact le_rfl

end
end Erdos366.ReplaceGate
