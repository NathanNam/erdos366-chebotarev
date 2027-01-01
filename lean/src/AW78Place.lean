import AW78Words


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

/-- Summation over fibers, with weights given by residue degrees and
ramification indices. No condition on the test function. -/
theorem weighted_sum (loc : V → P) (ram f : V → ℕ) (e : ℕ)
    (degree : ∀ p, ∑ v with loc v = p, ram v * f v = e) (z : P → ℝ) :
    (∑ v, (ram v : ℝ) * f v * z (loc v)) = (e : ℝ) * ∑ p, z p := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := loc) (s := Finset.univ) (by intros; simp),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = ∑ v with loc v = p, (ram v : ℝ) * f v * z p := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]
    _ = _ := by
      rw [← Finset.sum_mul, ← degree p]
      push_cast
      rfl

def factorProduct (p m : P → ℕ) : ℕ := ∏ i, p i ^ m i

omit [DecidableEq P] in
theorem factor_log (p m : P → ℕ) (hp : ∀ i, 0 < p i) :
    Real.log (factorProduct p m) = ∑ i, (m i : ℝ) * Real.log (p i) := by
  rw [factorProduct,Nat.cast_prod,Real.log_prod]
  · simp only [Nat.cast_pow,Real.log_pow]
  · exact fun i _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp i).ne')

def localLength (B D : ℕ) (special : P) (loc : V → P) (ram : V → ℕ)
    (m : P → ℕ) (v : V) : ℕ :=
  B * (ram v * m (loc v)) + if loc v = special then D else 0

def width (B D : ℕ) (special : P) (p m : P → ℕ) : ℝ :=
  D / (B : ℝ) * Real.log (p special) + Real.log (factorProduct p m)

end
end Erdos366.RawPacket
