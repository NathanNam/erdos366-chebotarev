import BA78Layer


namespace Erdos366.MatchCarry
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

variable {R k : Type} [CommRing R] [Field k] {t : R} {j : ℕ}

/-- If the residue is nonzero, multiplication by a lift of its inverse
recovers the last nonzero power. No choice of additive section is needed. -/
theorem top_annihilator (q : R →+* k) (surj : Function.Surjective q)
    (mod_t : ∀ a, q a = 0 ↔ t ∣ a) (last : t^j ≠ 0) (zero : t^(j+1) = 0)
    (a : R) : t^j*a = 0 ↔ q a = 0 := by
  have kill (z : R) (e : q z = 0) : t^j*z = 0 := by
    obtain ⟨b,rfl⟩ := (mod_t z).mp e
    rw [← mul_assoc,← pow_succ,zero,zero_mul]
  refine ⟨fun h => ?_,kill a⟩
  by_contra e
  obtain ⟨b,hb⟩ := surj (q a)⁻¹
  have z := kill (1-a*b) (by rw [map_sub,map_one,map_mul,hb,mul_inv_cancel₀ e,sub_self])
  rw [mul_sub,mul_one,← mul_assoc,h,zero_mul,sub_zero] at z
  exact last z

def truncation (q : R →+* k) (surj : Function.Surjective q)
    (mod_t : ∀ a, q a = 0 ↔ t ∣ a) (last : t^j ≠ 0) (zero : t^(j+1) = 0) :
    LastDigit R k where
  cut := q.toAddMonoidHom
  scale := AddMonoidHom.mul (t^j)
  lift y := (surj y).choose
  section_cut y := (surj y).choose_spec
  kill := top_annihilator q surj mod_t last zero

end
end Erdos366.MatchCarry
