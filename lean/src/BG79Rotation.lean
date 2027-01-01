import BG79Sum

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
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}
variable {L : Sector} {U c : ℝ}

open Real

def angular (B : Sector) := arctan B.hi - arctan B.lo

/-- Recentering preserves angular width and maximizes mass among rotations. -/
theorem turned (e : angular J = angular L) (sym : L.lo = -L.hi) :
    J.mass = cos ((arctan J.hi + arctan J.lo)/2) * L.mass := by
  unfold angular at e
  rw [sym,arctan_neg] at e
  let a := (arctan J.hi + arctan J.lo)/2
  have ep : arctan J.hi = a + arctan L.hi := by unfold a; linarith
  have em : arctan J.lo = a - arctan L.hi := by unfold a; linarith
  rw [Sector.mass_eq,Sector.mass_eq,← sin_arctan,← sin_arctan,← sin_arctan,← sin_arctan]
  change (sin (arctan J.hi)-sin (arctan J.lo))/2 =
    cos a * ((sin (arctan L.hi) - sin (arctan L.lo))/2)
  rw [ep,em,sym,arctan_neg,sin_neg,sin_add,sin_sub]
  ring

theorem turns_le (e : angular J = angular L) (sym : L.lo = -L.hi) : J.mass ≤ L.mass := by
  rw [turned e sym]
  exact mul_le_of_le_one_left L.mass_pos.le (cos_le_one _)

/-- The fresh inputs in the paper's local coordinates. A shape below
the root has the same angular width as either child in the preceding frame. -/
theorem next_shape {J : Sector} {g : OAI.NumberTheory.Beal.Angle} (e : Fits d J g) (hp : 0 < d) (hd : d ≤ 1/100)
    (side : Bool) :
    ∃ (p : 0 < radius d) (a : OAI.NumberTheory.Beal.Angle), Fits d (strip 0 (radius d) p) a ∧
      Shares a.left a.right (strip 0 (radius d) p) ∧
      angular (g.side side) = angular (strip 0 (radius d) p) := by
  obtain ⟨p,a,fit,k⟩ := layouts hp hd false
  have pos : 0 < half d (d^2/2) :=
    div_pos (sub_pos.mpr (arctan_strictMono (by nlinarith))) (by norm_num)
  have small : half d (d^2/2) < π/2 := by
    have w : 0 ≤ arctan (d-d^2/2) := arctan_nonneg.mpr (by nlinarith)
    unfold half
    linarith [arctan_lt_pi_div_two (d+d^2/2),Real.pi_pos]
  refine ⟨p,a,fit,k,?_⟩
  have h : arctan (radius d) = half d (d^2/2) :=
    arctan_tan (by linarith [Real.pi_pos]) small
  cases side
  · simp only [angular, OAI.NumberTheory.Beal.Angle.side_false,e.left_hi,e.left_lo, strip,zero_sub,zero_add,
      arctan_neg,h,half,show -d+d^2/2 = -(d-d^2/2) by ring,show -d-d^2/2 = -(d+d^2/2) by ring]
    ring
  · simp only [angular,OAI.NumberTheory.Beal.Angle.side_true,e.right_hi,e.right_lo, strip,zero_sub,zero_add,
      arctan_neg,h,half]
    ring

end
end Erdos366.ReplaceGate
