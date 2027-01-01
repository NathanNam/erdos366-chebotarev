import BF79Price

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {g : Angle} {J : Sector} {h d : ℝ}

theorem weighted {k t : ℝ} (fit : Fits d J g) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    J.mass*k - J.mass*(t+72*d*k) ≤ g.ω * (k*(1-10*g.η)-t) := by
  have le : g.ω ≤ J.mass := g.mass_mid ▸ Sector.mass_mono fit.subset
  have al := mul_le_mul fit.small le g.omega_pos.le (g.pos.le.trans fit.small)
  have e : J.mass*(1-72*d) ≤ g.ω*(1-10*g.η) := by linarith [fit.near]
  linarith [mul_le_mul_of_nonneg_right e hk, mul_le_mul_of_nonneg_right le ht]

def Account (B h q k d : ℝ) (c : Asymptotic u) : Prop :=
  0 ≤ Asymptotic.const u (h*B*q*k) - c ∧
  Asymptotic.const u (h*B*q*k) - c ≤ Asymptotic.const u (h*B*q*(Real.sqrt k + 72*d*k))

theorem deficit (s : Segre.Saturated T) (fit : Fits d J g) (n : ℕ)
    (F : Type) [Field F] [Finite F] (hh : 0 ≤ h) :
    Account J.mass h (Real.log (Nat.card F)) (2*(n:ℝ)) d (bill T g n F J h) := by
  refine ⟨sub_nonneg.mpr (upper T fit.inside n F hh),sub_le_comm.mp ?_⟩
  apply le_trans _ (lower s fit.subset fit.inside n F hh)
  rw [← map_sub,Asymptotic.const_le]
  have hq : 0 ≤ Real.log (Nat.card F) := Real.log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  have e := weighted fit (by positivity : 0 ≤ 2*(n:ℝ)) (Real.sqrt_nonneg (2*(n:ℝ)))
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg hh hq)]

end
end Erdos366.FreshGate
