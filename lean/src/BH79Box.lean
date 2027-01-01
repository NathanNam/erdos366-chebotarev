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

variable {R t z : ℝ}

/-- Actual endpoints can vary inside the two margins of an inner strip. -/
structure Band (R d z : ℝ) (B : Sector) : Prop where
  low : z-(1+slack R d)*halfWidth d ≤ B.lo
  left : B.lo ≤ z-core R d
  right : z+core R d ≤ B.hi
  high : B.hi ≤ z+(1+slack R d)*halfWidth d

theorem Band.inside (b : Band R d z B) (p : 0 < core R d) :
    strip z (core R d) p ≤ B := Sector.le_iff.mpr ⟨b.left,b.right⟩

theorem Band.tight (b : Band R d z B) (s : Scale R d) :
    z-d^2 ≤ B.lo ∧ B.hi ≤ z+d^2 := by
  have a := mul_le_mul_of_nonneg_right s.tiny s.widths.1.le
  have e : (1+slack R d)*halfWidth d ≤ d^2 := by
    unfold halfWidth at *
    nlinarith
  exact ⟨(sub_le_sub_left e z).trans b.low,b.high.trans (add_le_add_right e _)⟩

theorem Band.common (b : Band R d z B) (s : Scale R d) (at0 : |z| ≤ R*d+d) :
    B ≤ ambient := by
  have e := s.bounds
  have m := s.tiny
  obtain ⟨l,r⟩ := b.tight s
  rw [abs_le] at at0
  apply Sector.le_iff.mpr
  change -1 ≤ B.lo ∧ B.hi ≤ 1
  constructor <;> nlinarith [s.pos]

structure Triple (R d t : ℝ) (B C J : Sector) : Prop where
  slope : |t| ≤ R*d
  left : Band R d (t-d) B
  right : Band R d (t+d) C
  middle : Band R d t J

theorem Triple.separate (a : Triple R d t B C J) (s : Scale R d) :
    Shares B C J := by
  have hp := s.pos
  have hd := s.bounds.2.2.1
  obtain ⟨bl,bu⟩ := a.left.tight s
  obtain ⟨cl,cu⟩ := a.right.tight s
  obtain ⟨jl,ju⟩ := a.middle.tight s
  refine ⟨by nlinarith,by nlinarith,?_⟩
  intro x hx y hy z hz
  rw [Sector.mem_iff] at hx hy hz
  have gap : 0 < z-x := by nlinarith
  rw [le_div_iff₀ gap,le_div_iff₀ gap]
  constructor <;> nlinarith

theorem Triple.common (a : Triple R d t B C J) (s : Scale R d) :
    B ≤ ambient ∧ C ≤ ambient ∧ J ≤ ambient := by
  have ht := abs_le.mp a.slope
  have hp := s.pos
  exact ⟨a.left.common s (by rw [abs_le]; constructor <;> linarith),
    a.right.common s (by rw [abs_le]; constructor <;> linarith),
    a.middle.common s (by rw [abs_le]; constructor <;> linarith)⟩


end
end Erdos366.SiteGate
