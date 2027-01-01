import BH79Box
import BH79Mass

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

variable {R t z x y m a q r u v : ℝ}

theorem Scale.aperture (s : Scale R d) :
    0 < 10*Real.sqrt (shareMass R d) ∧
    (10*Real.sqrt (shareMass R d))^2 = 100*shareMass R d ∧
    5*d ≤ 10*Real.sqrt (shareMass R d) ∧ 10*Real.sqrt (shareMass R d) ≤ 7.1*d := by
  obtain ⟨lo,hi,pos⟩ := s.masses
  unfold halfWidth at hi
  have h := s.pos
  have k : 0 < 10*Real.sqrt (shareMass R d) := by positivity
  have e : (10*Real.sqrt (shareMass R d))^2 = 100*shareMass R d := by
    rw [mul_pow,Real.sq_sqrt pos.le]; ring
  exact ⟨k,e,by nlinarith,by nlinarith⟩

theorem Scale.ratios (s : Scale R d) (ha : 5*d ≤ a)
    (hx : t-d-d^2 ≤ x ∧ x ≤ t-d+d^2) (hy : t+d-d^2 ≤ y ∧ y ≤ t+d+d^2)
    (hz : t-d^2 ≤ z ∧ z ≤ t+d^2)
    (hr : 0 ≤ r) (ht : u+v=r) (hv : u*x+v*y=r*z) :
    u ∈ Set.Icc ((1-a)/2*r) ((1+a)/2*r) ∧ v ∈ Set.Icc ((1-a)/2*r) ((1+a)/2*r) := by
  have hp := s.pos
  have hd := s.bounds.2.2.1
  have gap : d ≤ y-x := by nlinarith
  have up := mul_le_mul ha gap hp.le (by linarith)
  have ab : |x+y-2*z| ≤ a*(y-x) := by rw [abs_le]; constructor <;> nlinarith
  have e : (u-v)*(y-x) = r*(x+y-2*z) := by linear_combination (x+y)*ht - 2*hv
  have k : |u-v| ≤ r*a := by
    apply le_of_mul_le_mul_right _ (hp.trans_le gap)
    rw [← abs_of_pos (hp.trans_le gap), ← abs_mul, e, abs_mul, abs_of_nonneg hr,
        abs_of_pos (hp.trans_le gap),mul_assoc]
    exact mul_le_mul_of_nonneg_left ab hr
  have m := abs_le.mp k
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem Scale.backup (s : Scale R d) (ht : |t| ≤ R*d)
    (ha : 5*d ≤ a) (q0 : q = (1+d)*core R d) (pq : 0 < q) :
    strip t q pq ≤ ambient ∧ (strip t q pq).mass ≤ (1+a)*shareMass R d := by
  have p := s.pos
  have hd := s.bounds.2.2.1
  have l := abs_le.mp (ht.trans (s.bounds.2.1.trans s.tiny))
  have k := s.wide.2
  constructor
  · rw [Sector.le_iff]; simp only [strip,ambient]; constructor <;> nlinarith
  · apply (mass_upper _).trans
    change (t+q-(t-q))/2 ≤ _
    have z : 1+d ≤ (1+a)*(1-d) := by nlinarith
    unfold shareMass
    linarith only [mul_le_mul_of_nonneg_right z s.widths.2.2.1.le,q0]


end
end Erdos366.SiteGate
