import FieldLocal
import FieldBare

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

def weightedPeak (x y : F) (p : Nat.Primes) :=
  ∑ v : PPlace F p.val, v.place.weight * adjusted x y p v

def primeSet (a b : ℕ) : Finset Nat.Primes := support a b

def traceValue (a b : ℕ) :=
  (∑ p ∈ primeSet a b, primeValue (orient a b) p) -
    (Profile366.mass * Profile366.arch a b + Asource + Profile366.contact)/2

theorem weighted_eq (x y : F) (p : Nat.Primes) :
    weightedPeak x y p = (∑ v : PPlace F p.val, v.place.weight * localTop x y p v) -
      Profile366.mass * heightAt x y p := by
  unfold weightedPeak adjusted heightAt logSize
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  ring

theorem Realizes.prime (h : Realizes a b e Z U) (p : Nat.Primes) :
    (∑ i, weightedPeak (lhsMark U i) (rhsMark Z U i) p)/24 =
      primeValue (orient a b) p := by
  unfold weightedPeak
  rw [sum_comm,sum_div]
  simp_rw [← mul_sum,mul_div_assoc,place_eq h.zeta h.poly p]
  rw [← sum_mul,sum_weights,one_mul]

theorem peak_split (S : Finset Nat.Primes) (x y : F) :
    peak S x y = (∑ p ∈ S, weightedPeak x y p) - Profile366.mass * archMean x y -
      (Asource + Profile366.contact)/2 := by
  simp only [peak,Target,height,weighted_eq,sum_sub_distrib,← mul_sum]
  have hs : (∑ p ∈ S, heightAt x y p) = finiteHeight S x y := rfl
  rw [hs]
  ring

theorem Realizes.mean (h : Realizes a b e Z U) :
    peakMean (primeSet a b) Z U = traceValue a b := by
  have hv := arch_sum e _ U h.poly Z h.zeta
  have hv' : (∑ i, archMean (lhsMark U i) (rhsMark Z U i)) = 12 * Profile366.arch a b := by
    unfold lhsMark rhsMark
    linarith only [hv,h.average]
  have hh : (∑ i, ∑ p ∈ primeSet a b, weightedPeak (lhsMark U i) (rhsMark Z U i) p)/24 =
      ∑ p ∈ primeSet a b, primeValue (orient a b) p := by
    rw [sum_comm,sum_div]
    exact sum_congr rfl (fun p _ => h.prime p)
  unfold peakMean traceValue
  simp only [peak_split,sum_sub_distrib,← mul_sum,hv',sum_const,card_univ,cardIdx,nsmul_eq_mul]
  push_cast
  linarith only [hh]

#check Realizes.prime
#check Realizes.mean

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms weightedPeak
#print axioms primeSet
#print axioms traceValue
#print axioms weighted_eq
#print axioms Realizes.prime
#print axioms peak_split
#print axioms Realizes.mean
