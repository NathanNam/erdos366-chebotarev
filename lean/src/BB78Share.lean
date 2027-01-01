import BB78Minimum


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

theorem share_pos (g : Between B J C) (e : Equilibrium B J C s t) : 0 < s := by
  obtain ⟨hs,_,h,l,hl,m,hm,r,hr,w⟩ := e
  refine lt_of_le_of_ne hs ?_
  intro eq
  have ht : t = 1 := by linarith
  rw [← eq,ht,zero_mul,one_mul,zero_add] at w
  rcases g with d|d
  · exact (lt_of_le_of_lt hm.2 (lt_of_lt_of_le d.2 hr.1)).ne w
  · exact (lt_of_le_of_lt hr.2 (lt_of_lt_of_le d.1 hm.1)).ne w.symm

theorem heat_flip (g : Between B J C) (a b : ℝ) :
    heat B J C a b = heat C J B b a := by
  have k : Between C J B := Or.symm g
  obtain ⟨s,t,h,v⟩ := (certify g a b).1
  obtain ⟨u,w,f,y⟩ := (certify k b a).1
  exact le_antisymm ((heat_le g a b (equilibrium_flip f)).trans_eq ((add_comm ..).trans y))
    ((heat_le k b a (equilibrium_flip h)).trans_eq ((add_comm ..).trans v))

theorem lift_left (g : Between B J C) (b H : ℝ) : ∃ a, H ≤ heat B J C a b := by
  let c := heat B J C 1 0
  have hc : 0 < c := by
    obtain ⟨s,t,h,v⟩ := (certify g 1 0).1
    unfold c
    rw [← v,mul_one,mul_zero,add_zero]
    exact share_pos g h
  let d := max (H-b) 0 / c
  have hd : 0 ≤ d := div_nonneg (le_max_right _ _) hc.le
  have ge : H-b ≤ c*d := by
    unfold d
    rw [mul_div_cancel₀ _ hc.ne']
    exact le_max_left _ _
  refine ⟨b+d,?_⟩
  obtain ⟨s,t,h,v⟩ := (certify g (b+d) b).1
  have hs : c ≤ s := by simpa only [mul_one,mul_zero,add_zero] using heat_le g 1 0 h
  have e := ge.trans (mul_le_mul_of_nonneg_right hs hd)
  linarith only [e,v,congrArg (fun u => u*b) h.2.2.1]

end
end Erdos366.GateHeat
