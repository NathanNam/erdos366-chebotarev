import AW78Place


namespace Erdos366.RawPacket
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

variable {V P : Type} [Fintype V] [Fintype P] [DecidableEq P]
    {k : V → Type} [∀ v, Fintype (k v)]

/-- The exact count from the place degrees, including the additional
digits only over the distinguished unramified prime. -/
theorem width_count {B D e : ℕ} {s : P} {p m : P → ℕ} {loc : V → P} {ram f : V → ℕ}
    (hB : 0 < B) (hp : ∀ i, 0 < p i)
    (degree : ∀ i, ∑ v with loc v = i, ram v * f v = e)
    (unram : ∀ v, loc v = s → ram v = 1)
    (hk : ∀ v, Fintype.card (k v) = p (loc v) ^ f v) :
    volume k (localLength B D s loc ram m) = B * (e : ℝ) * width B D s p m := by
  let z := fun i => B * ((m i : ℝ) * Real.log (p i)) +
    if i = s then D * Real.log (p s) else 0
  have hz : (∑ i, z i) = (B : ℝ) * Real.log (factorProduct p m) +
      D * Real.log (p s) := by
    simp [z,Finset.sum_add_distrib,← Finset.mul_sum,factor_log p m hp]
  have ha : volume k (localLength B D s loc ram m) =
      ∑ v, (ram v : ℝ) * f v * z (loc v) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [hk, Nat.cast_pow, Real.log_pow]
    by_cases hv : loc v = s
    · simp only [z,localLength,unram v hv,hv,ite_true, Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      ring
    · simp only [z,localLength,ite_eq_right hv,add_zero,Nat.cast_mul]
      ring
  rw [ha,weighted_sum loc ram f e degree z,hz,width]
  have bn : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  field_simp
  ring

end
end Erdos366.RawPacket
