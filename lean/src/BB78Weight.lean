import BA78Endpoint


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

def Forward (B J C : Sector) := B.hi < J.lo ∧ J.hi < C.lo

def Between (B J C : Sector) := Forward B J C ∨ Forward C J B

def Equilibrium (B J C : Sector) (s t : ℝ) :=
  0 ≤ s ∧ 0 ≤ t ∧ s+t = 1 ∧ ∃ l ∈ B, ∃ m ∈ J, ∃ r ∈ C, m = s*l + t*r

def Support (B J C : Sector) (a b H : ℝ) (p : Plane) :=
  (∀ l ∈ B, temp l p ≤ a) ∧ (∀ r ∈ C, temp r p ≤ b) ∧ (∀ m ∈ J, H ≤ temp m p)

theorem equilibrium_flip (e : Equilibrium B J C s t) : Equilibrium C J B t s := by
  obtain ⟨hs,ht,h,l,hl,m,hm,r,hr,eq⟩ := e
  exact ⟨ht,hs,(add_comm ..).trans h,r,hr,m,hm,l,hl,eq.trans (add_comm ..)⟩

theorem support_bound {p : Plane} (h : Support B J C a b H p) (e : Equilibrium B J C s t) :
    H ≤ s*a+t*b := by
  obtain ⟨hs,ht,h₁,l,hl,m,hm,r,hr,eq⟩ := e
  calc
    H ≤ temp m p := h.2.2 m hm
    _ = s*temp l p + t*temp r p := by
      rw [eq]
      unfold temp
      linear_combination -p 1 * h₁
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h.1 l hl) hs)
      (mul_le_mul_of_nonneg_left (h.2.1 r hr) ht)

theorem ratio_weights (g : Forward B J C) {l m r : ℝ}
    (hl : l ∈ B) (hm : m ∈ J) (hr : r ∈ C) :
    Equilibrium B J C ((r-m)/(r-l)) ((m-l)/(r-l)) := by
  have u : l < m := lt_of_le_of_lt hl.2 (lt_of_lt_of_le g.1 hm.1)
  have v : m < r := lt_of_le_of_lt hm.2 (lt_of_lt_of_le g.2 hr.1)
  have w := sub_pos.mpr (u.trans v)
  refine ⟨div_nonneg (sub_nonneg.mpr v.le) w.le,div_nonneg (sub_nonneg.mpr u.le) w.le,
    ?_,l,hl,m,hm,r,hr,?_⟩
  · rw [← add_div,div_eq_iff w.ne']
    ring
  · field_simp
    ring

end
end Erdos366.GateHeat
