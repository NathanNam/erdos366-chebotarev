import BB78Weight


namespace Erdos366.GateHeat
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
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift
open Erdos366.MatchCarry

variable {B J C I : Sector} {a b s t H : ℝ}

def joinPlane (l r a b : ℝ) : Plane := !₂[(b-a)/(r-l),a-((b-a)/(r-l))*l]

def blend (l m r a b : ℝ) := (r-m)/(r-l)*a + (m-l)/(r-l)*b

theorem line_value (l r m a b : ℝ) (h : l < r) :
    temp m (joinPlane l r a b) = blend l m r a b := by
  have p := sub_pos.mpr h
  simp only [joinPlane,blend,temp]
  simp
  field_simp
  ring

theorem line_change (l r x y a b : ℝ) :
    temp y (joinPlane l r a b) - temp x (joinPlane l r a b) =
      ((b-a)/(r-l))*(y-x) := by
  simp [temp,joinPlane]
  ring

theorem line_ends {l r : ℝ} (h : l < r) :
    temp l (joinPlane l r a b) = a ∧ temp r (joinPlane l r a b) = b := by
  simp [line_value l r _ _ _ h,blend,(sub_pos.mpr h).ne']

theorem rising (g : Forward B J C) (h : a ≤ b) :
    Support B J C a b (blend B.hi J.lo C.hi a b) (joinPlane B.hi C.hi a b) := by
  have e := g.1.trans (J.lt.trans (g.2.trans C.lt))
  have inc : Monotone (fun m => temp m (joinPlane B.hi C.hi a b)) := by
    intro x y hxy
    apply sub_nonneg.mp
    rw [line_change]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr h) (sub_pos.mpr e).le) (sub_nonneg.mpr hxy)
  obtain ⟨p,q⟩ := line_ends (a := a) (b := b) e
  exact ⟨fun l hl => (inc hl.2).trans_eq p,fun r hr => (inc hr.2).trans_eq q,
    fun m hm => le_trans (line_value _ _ _ _ _ e).symm.le (inc hm.1)⟩

theorem falling (g : Forward B J C) (h : b ≤ a) :
    Support B J C a b (blend B.lo J.hi C.lo a b) (joinPlane B.lo C.lo a b) := by
  have e := B.lt.trans (g.1.trans (J.lt.trans g.2))
  have dec : Antitone (fun m => temp m (joinPlane B.lo C.lo a b)) := by
    intro x y hxy
    apply sub_nonpos.mp
    rw [line_change]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_pos.mpr e).le) (sub_nonneg.mpr hxy)
  obtain ⟨p,q⟩ := line_ends (a := a) (b := b) e
  exact ⟨fun l hl => (dec hl.1).trans_eq p,fun r hr => (dec hr.1).trans_eq q,
    fun m hm => le_trans (line_value _ _ _ _ _ e).symm.le (dec hm.2)⟩

end
end Erdos366.GateHeat
