import BH79Sum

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

variable {R q : ℝ}

theorem half_le (s : Scale R d) : halfWidth d ≤ 2*(origin s).mass := by
  have e := s.inner (z := 0) (by
    rw [abs_zero]
    have := s.pos
    have := s.two
    positivity)
  have le : strip 0 (core R d) s.widths.2.2.1 ≤ origin s :=
    Sector.le_iff.mpr ⟨sub_le_sub_left s.widths.2.2.2 _,add_le_add_right s.widths.2.2.2 _⟩
  have a := s.masses.1.trans (e.trans (Sector.mass_mono le))
  unfold halfWidth
  linarith

theorem amount_root (s : Scale R d) (hq : 0 ≤ q) (hh : 0 ≤ h) (n : ℕ) :
    amount R d q h n ≤ 2 * (h*(origin s).mass*q*
      (Real.sqrt (n:ℝ) + error R d*(n:ℝ))) := by
  have m : 0 ≤ error R d := by unfold error; linarith [s.pos,s.bounds.2.2.2]
  calc
    _ ≤ h*(2*(origin s).mass)*q*(Real.sqrt (n:ℝ) + error R d*(n:ℝ)) := by
      unfold amount
      have le := half_le s
      gcongr
    _ = _ := by ring

def coefficient (R : ℝ) := 128*R^2+72

theorem normal (R d : ℝ) (kn : 0 < n) :
    Real.sqrt (n:ℝ)+error R d*(n:ℝ) ≤
      coefficient R * n * ((Real.sqrt (n:ℝ))⁻¹+d) := by
  have r : 0 < Real.sqrt (n:ℝ) := by positivity
  have u : 1 ≤ coefficient R := by unfold coefficient; nlinarith
  have v : error R d = coefficient R*d := by unfold coefficient error slack; ring
  have m : (n:ℝ)*(Real.sqrt (n:ℝ))⁻¹ = Real.sqrt (n:ℝ) := by
    rw [← div_eq_mul_inv, div_eq_iff r.ne',← sq, Real.sq_sqrt (by positivity)]
  rw [v,mul_add (coefficient R * n),mul_assoc (coefficient R) (n:ℝ),m]
  linarith only [mul_le_mul_of_nonneg_right u r.le]

def constant (R : ℝ) (D : ℕ) := 2 * 7^D * coefficient R

theorem large (s : Scale R d) (t : Layout ambient J n)
    (kn : 0 < n) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    factorSum (plan t) * amount R d q h n ≤
      constant R (depth (plan t)) * h * (origin s).mass * n * q *
        ((Real.sqrt (n:ℝ))⁻¹ + d) := by
  rw [factor_eq]
  have u := (origin s).mass_pos
  calc
    _ ≤ (7:ℝ)^depth (plan t) * amount R d q h n :=
      mul_le_mul_of_nonneg_right (weight_depth t) (amount_nn s hq hh n)
    _ ≤ (7:ℝ)^depth (plan t) * (2 * (h*(origin s).mass*q*
        (coefficient R*n*((Real.sqrt (n:ℝ))⁻¹+d)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (amount_root s hq hh n).trans
      have e := normal R d kn
      gcongr
    _ = _ := by unfold constant; ring


end
end Erdos366.SiteGate
