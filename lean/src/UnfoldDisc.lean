import UnfoldPrime
import UnfoldMass

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

theorem zero_shift (hs : LabelProfile T x) (ht : LabelProfile T y)
    (hx : D.Step x) (hy : D.Step y) (p : Nat.Primes) (δ : ℝ) :
    slice T D x y p δ 0 = slice T D x y p 0 0 +
      δ * ∫ w in Set.Ico (D.z 0) (D.z D.N),
        avg M (fun a => T.sample x a w * T.sample y a w) / w^2 := by
  let I := Set.Ico (D.z 0) (D.z D.N)
  have h0 : IntegrableOn
      (fun w => kernel M p 0 (samples T x) (samples T y) 0 w / w^2) I :=
    (kernel_integrable T p 0 hx hy 0).mono_set (fun _ h => D.positive.trans_le h.1)
  have h1 := (mass_integrable T hs ht hx hy).const_mul δ
  simp only [slice,pow_zero,div_one,one_mul]
  rw [← integral_const_mul,← integral_add h0 h1]
  refine setIntegral_congr_fun measurableSet_Ico fun w _ => ?_
  simp only [kernel,ite_true,samples]
  ring

omit [IsGalois ℚ K] in
theorem other_shift (D : Mesh) (x y : Prof K) (p : Nat.Primes) (δ : ℝ) (r : ℕ) :
    slice T D x y p δ (r+1) = slice T D x y p 0 (r+1) := by
  simp only [slice,kernel,Nat.succ_ne_zero,ite_false]

theorem off_disc (hs : LabelProfile T x) (ht : LabelProfile T y)
    (hx : D.Step x) (hy : D.Step y) (p : Nat.Primes) :
    primeMix T D x y p = seriesPart T D x y p 0 +
      RealLocal.delta p K (Module.finrank ℚ K) * ((R2 (x+y) - R2 x - R2 y) / 2) := by
  rw [prime_unfold T hs ht hx hy p, mass_eq T hs ht hx hy]
  unfold seriesPart
  rw [sum_range_succ',sum_range_succ' (f:=slice T D x y p 0),
    zero_shift T hs ht hx hy p (discShare K p)]
  have h : (∑ i ∈ range D.M, slice T D x y p (discShare K p) (i+1)) =
      ∑ i ∈ range D.M, slice T D x y p 0 (i+1) :=
    sum_congr rfl fun i _ => other_shift T D x y p (discShare K p) i
  rw [h]
  unfold discShare RealLocal.delta RealLocal.disc
  ring

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.zero_shift
#print axioms Reflection.other_shift
#print axioms Reflection.off_disc
