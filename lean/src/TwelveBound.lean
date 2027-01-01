import TwelveTotal

namespace Global366.Twelve
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField Polynomial IntermediateField Module
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ} {p : Nat.Primes}
variable {T : Family E}

def majorant (a : ℕ) : ℝ :=
  0.020672 * log a + 1.4065 + 0.00905375 * log (supported (arithSet a) a) -
    4/15 * log (Cost.singleProduct a)

/-- No assumption that E is a minimal splitting field. -/
theorem finite_error (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ho : Off (arithSet a) (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T) :
    gain (arithSet a) T - Target (1-u) (Z-Z^2*u) (arithSet a) < majorant a := by
  let x := 1-u
  let y := Z-Z^2*u
  have heq : (∑ p ∈ arithSet a, localBalance x y T p) =
      threshold a x y + relaxedTarget a x y (arithSet a) - gain (arithSet a) T := by
    rw [threshold]
    unfold localBalance
    rw [sum_sub_distrib,← mul_sum]
    have eq : (∑ p ∈ arithSet a, heightAt x y p) = finiteHeight (arithSet a) x y := rfl
    rw [eq]
    have he := residual_sum ha hz hu hn T
    change (∑ p ∈ arithSet a, residual x y T p) = _ at he
    linarith only [he]
  have hw : threshold a x y < baseLine a + 1.3555 := by
    rw [threshold_formula a ho,Asource_eq]
    unfold coef Profile366.contact
    linarith only [triangle_lower ha hz hu hn,fee_lower,Real.log_two_gt_d9,Real.log_two_lt_d9,
      Spectral93.log_three.1,Spectral93.log_three.2]
  rw [baseLine,coef] at hw
  rw [relaxedTarget] at heq
  dsimp only [x,y] at hw heq
  unfold majorant
  linarith only [support_limit ha hz hu hn ht,heq,hw,log_natCast_nonneg a]

theorem sufficient (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ho : Off (arithSet a) (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T)
    (hc : majorant a ≤ 0) :
    gain (arithSet a) T ≤ Target (1-u) (Z-Z^2*u) (arithSet a) := by
  linarith only [finite_error ha hz hu hn ho ht,hc]

theorem powerful_open (ha : 2^60 ≤ a) (hb : Nat.Full 2 (a-1)) :
    0 < majorant a := by
  rw [majorant,Cost.single_full ha hb,Nat.cast_one,log_one]
  linarith only [log_natCast_nonneg a,log_natCast_nonneg (supported (arithSet a) a)]
#check finite_error

end
end Global366.Twelve
open Global366.Twelve
#print axioms majorant
#print axioms finite_error
#print axioms sufficient
#print axioms powerful_open
