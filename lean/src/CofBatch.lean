import CofAverage
import CofDefect

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ} {ε τ : ℝ}
variable {Z : F} {U : Idx → F} {V : Idx → Family F} {v : Idx → ℝ} {B : Finset Nat.Primes}

def Batch (Z : F) (U : Idx → F) (V : Idx → Family F) (n : ℕ) (ε : ℝ) (v : Idx → ℝ) : Prop :=
  ∀ i, Recorded (lhsMark U i) (rhsMark Z U i) (V i) n ε (v i)

def active (Z : F) (U : Idx → F) (V : Idx → Family F) : Finset Idx :=
  univ.filter fun i => SlotStable (lhsMark U i) (rhsMark Z U i) (V i)

/-- Average with denominator 24. Each unstable mark contributes zero. -/
def meanDeficit (Z : F) (U : Idx → F) (V : Idx → Family F) (v : Idx → ℝ) : ℝ :=
  (∑ i ∈ active Z U V, v i) / 24

theorem batch_exists (ha : allowed B Z U V)
    (hc : ∀ i, AtCost (lhsMark U i) (rhsMark Z U i) n ε) :
    ∃ v, Batch Z U V n ε v := by
  choose v hv using fun i => record_exists (ha i).1 (hc i)
  exact ⟨v,hv⟩

omit [IsGalois ℚ F] in
theorem sum_active (Z : F) (U : Idx → F) (V : Idx → Family F) :
    gapSum Z U V = ∑ i ∈ active Z U V,
      (GainLink.charge (V i) - GainLink.allowance (lhsMark U i) (rhsMark Z U i)) := by
  unfold gapSum active stableGap
  rw [sum_filter]

theorem batch_accounting (hnr : ∀ i, Nonrational (lhsMark U i) (rhsMark Z U i))
    (ha : allowed B Z U V) (hn : 0 < n) (he : Even n) (hv : Batch Z U V n ε v) :
    gapSum Z U V / 24 ≤ meanDeficit Z U V v +
      ((active Z U V).card:ℝ)/24 * (0.023835 + ε) := by
  have h := sum_le_sum (s:=active Z U V) (fun i _ =>
    record_bound (hnr i) (ha i).1 hn he (hv i))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  rw [sum_active,meanDeficit]
  linarith only [h]

theorem batch_bound (hnr : ∀ i, Nonrational (lhsMark U i) (rhsMark Z U i))
    (ha : allowed B Z U V) (hn : 0 < n) (he : Even n) (hv : Batch Z U V n ε v)
    (hp : 0 ≤ ε) :
    gapSum Z U V / 24 ≤ meanDeficit Z U V v + (0.023835 + ε) := by
  refine (batch_accounting hnr ha hn he hv).trans (add_le_add le_rfl ?_)
  apply mul_le_of_le_one_left (by positivity)
  have hh := card_le_univ (active Z U V)
  rw [cardIdx] at hh
  exact (div_le_one (by norm_num : (0:ℝ) < 24)).mpr (by exact_mod_cast hh)

theorem batch_nonpos (hc : LengthComparison) (hi : Imaginary F)
    (hnr : ∀ i, Nonrational (lhsMark U i) (rhsMark Z U i))
    (ha : allowed B Z U V) (hn : 0 < n) (he : Even n) (hv : Batch Z U V n ε v) :
    meanDeficit Z U V v ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num : (0:ℝ) ≤ 24)
  apply sum_nonpos
  intro i hi'
  exact record_nonpos hc hi (hnr i) (ha i).1 (mem_filter.mp hi').2 hn he (hv i)

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms Batch
#print axioms active
#print axioms meanDeficit
#print axioms batch_exists
#print axioms sum_active
#print axioms batch_accounting
#print axioms batch_bound
#print axioms batch_nonpos
