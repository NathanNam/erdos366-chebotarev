import FieldRemoved

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] {a b M : ℕ} {R : Idx → ℂ}
  {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ} {V : Idx → Family F}
  {x y : F} {A : ℤ} {p : Nat.Primes} {δ : ℝ}
open Real

/-- Remove exactly the negative term forced by single prime factors at p ≥ 5. -/
def corrected (a : ℕ) (p : Nat.Primes) :=
  primeValue (orient a (a-1)) p + 4/15 * log (Cost.single a p)

def reducedValue (a : ℕ) :=
  (∑ p ∈ costSet a, corrected a p) -
    (Profile366.mass * Profile366.arch a (a-1) + Asource + Profile366.contact)/2

theorem corrected_single (ha : 2^60 ≤ a) (hp : 5 ≤ p.val)
    (hm : (a-1).factorization p.val = 1) : corrected a p = 0 := by
  rw [corrected,Cost.single,ite_eq_left ⟨hp,hm⟩,prime_single ha hp hm]
  ring

theorem corrected_removed (ha : 2^60 ≤ a) (hp : p ∈ arithSet a) (hn : p ∉ costSet a) :
    corrected a p = 0 := by
  rw [corrected,prime_removed ha hp hn]
  ring

theorem reduced_eq (ha : 2^60 ≤ a) :
    reducedValue a = traceValue a (a-1) + 4/15 * log (Cost.singleProduct a) := by
  have hs : (∑ p ∈ costSet a, corrected a p) = ∑ p ∈ arithSet a, corrected a p :=
    sum_subset (filter_subset _ _) (fun _ h n => corrected_removed ha h n)
  rw [reducedValue,hs,traceValue,Cost.single_log]
  rw [show primeSet a (a-1) = arithSet a from rfl]
  simp only [corrected,sum_add_distrib,← mul_sum]
  ring

theorem reduced_powerful (ha : 2^60 ≤ a) (hb : Nat.Full 2 (a-1)) :
    reducedValue a = traceValue a (a-1) := by
  rw [reduced_eq ha,Cost.single_full ha hb,Nat.cast_one,log_one,mul_zero,add_zero]

#check reduced_eq

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms corrected
#print axioms reducedValue
#print axioms corrected_single
#print axioms corrected_removed
#print axioms reduced_eq
#print axioms reduced_powerful
