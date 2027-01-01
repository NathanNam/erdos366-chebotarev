import OrientBand

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (T : Slots K M) {D : Mesh} {x y : Prof K}

def primeMix (D : Mesh) (x y : Prof K) (p : Nat.Primes) :=
  Real.log p.val * ∫ u in Set.Ico (D.z 0) (p.val * D.z 0), bandMix T p D.M x y u / u^2

theorem at_mix (v : PPlace K p.val) (hs : LabelProfile T x)
    (hx : D.Step x) (hy : D.Step y) :
    fullContactAt (D.z 0) D.M v (x+y) - fullContactAt (D.z 0) D.M v x -
      fullContactAt (D.z 0) D.M v y = primeMix T D x y p := by
  have ha := full_integrable (stepPlus hx hy) D.positive D.M v
  have hb := full_integrable hx D.positive D.M v
  have hc := full_integrable hy D.positive D.M v
  unfold fullContactAt primeMix
  rw [← mul_sub,← mul_sub,← integral_sub' ha hb,← integral_sub (ha.sub hb) hc]
  simp only [Pi.sub_apply,← sub_div,band_mix T v D.M x y hs]

theorem prime_mix (hs : LabelProfile T x) (hx : D.Step x) (hy : D.Step y)
    (p : Nat.Primes) :
    fullContactPrime (D.z 0) D.M (x+y) p - fullContactPrime (D.z 0) D.M x p -
      fullContactPrime (D.z 0) D.M y p = primeMix T D x y p := by
  simp only [fullContactPrime,← sum_sub_distrib,← mul_sub,at_mix T _ hs hx hy,
    ← sum_mul,sum_weights,one_mul]

theorem hasSum_mix (hs : LabelProfile T x) (hx : D.Step x) (hy : D.Step y) :
    HasSum (primeMix T D x y) (D.C (x+y) - D.C x - D.C y) := by
  have ha := (full_summable (stepPlus hx hy) D.positive D.M).hasSum
  have hb := (full_summable hx D.positive D.M).hasSum
  have hc := (full_summable hy D.positive D.M).hasSum
  exact ((ha.sub hb).sub hc).congr_fun (fun p => (prime_mix T hs hx hy p).symm)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms at_mix
#print axioms prime_mix
#print axioms hasSum_mix
