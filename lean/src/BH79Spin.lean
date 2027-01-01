import BH79Turn
import BH79Box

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

variable {R t z b : ℝ}
open Real

/-- Endpoints expressed in the local angular frame at slope t. -/
structure Spin (t z b : ℝ) (B : Sector) : Prop where
  lo : arctan B.lo = arctan t + arctan (z-b)
  hi : arctan B.hi = arctan t + arctan (z+b)

def Facing (d t : ℝ) (J : Sector) :=
  ∃ b, (1-d)*halfWidth d ≤ b ∧ b ≤ halfWidth d ∧ Spin t 0 b J

def pivot (J : Sector) := tan ((arctan J.hi + arctan J.lo)/2)

theorem pivot_eq (B : Sector) :
    arctan (pivot B) = (arctan B.hi + arctan B.lo)/2 := by
  unfold pivot
  rw [arctan_tan]
  · linarith [neg_pi_div_two_lt_arctan B.hi,neg_pi_div_two_lt_arctan B.lo]
  · linarith [arctan_lt_pi_div_two B.hi,arctan_lt_pi_div_two B.lo]

theorem Facing.unique (e : Facing d t J) : pivot J = t := by
  obtain ⟨b,_,_,lo,hi⟩ := e
  apply arctan_strictMono.injective
  rw [pivot_eq,lo,hi,zero_add,zero_sub,arctan_neg]
  ring

theorem Scale.endpoints (s : Scale R d) (hz : |z| ≤ d)
    (l : (1-d)*halfWidth d ≤ b) (u : b ≤ halfWidth d) :
    |z-b| ≤ 2*d ∧ |z+b| ≤ 2*d := by
  obtain ⟨p,k,_⟩ := s.widths
  have a : 0 < (1-d)*halfWidth d := mul_pos (by linarith [s.bounds.2.2.1]) p
  rw [abs_le] at hz
  simp only [abs_le]
  constructor <;> constructor <;> linarith

theorem spun (s : Scale R d) (ht : |t| ≤ R*d) (hz : |z| ≤ d) :
    ∃ B, Spin t z (halfWidth d) B := by
  have p := s.widths.1
  obtain ⟨l,r⟩ := s.endpoints hz (mul_le_of_le_one_left p.le (by linarith [s.pos])) le_rfl
  have el := s.turn_angle ht l
  have er := s.turn_angle ht r
  have lt : turn t (z-halfWidth d) < turn t (z+halfWidth d) := by
    rw [← arctan_lt_arctan_iff,el,er,add_lt_add_iff_left,arctan_lt_arctan_iff]
    linarith
  exact ⟨⟨_,_,lt⟩,el,er⟩

theorem Spin.band (e : Spin t z b B) (s : Scale R d) (ht : |t| ≤ R*d)
    (hz : |z| ≤ d) (l : (1-d)*halfWidth d ≤ b) (u : b ≤ halfWidth d) :
    Band R d (t+z) B := by
  obtain ⟨x,y⟩ := s.endpoints hz l u
  have el := arctan_strictMono.injective (e.lo.trans (s.turn_angle ht x).symm)
  have er := arctan_strictMono.injective (e.hi.trans (s.turn_angle ht y).symm)
  have dl := abs_le.mp (s.turn_error ht x)
  have dr := abs_le.mp (s.turn_error ht y)
  have k := mul_le_mul_of_nonneg_right s.bounds.1 s.widths.1.le
  have p := mul_pos s.bounds.2.2.2 s.widths.1
  constructor <;> try unfold core
  all_goals linarith


end
end Erdos366.SiteGate
