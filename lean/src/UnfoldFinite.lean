import UnfoldDisc

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

def contributing (M : ℕ) (D : Mesh) : Finset Nat.Primes :=
  (insert M (range ⌈D.z D.N / D.z 0⌉₊)).subtype Nat.Prime

theorem contributing_iff (M : ℕ) (D : Mesh) (p : Nat.Primes) :
    p ∈ contributing M D ↔ p.val = M ∨ (p.val:ℝ)*D.z 0 < D.z D.N := by
  have h : p ∈ contributing M D ↔ p.val ∈ insert M (range ⌈D.z D.N / D.z 0⌉₊) :=
    Finset.mem_subtype
  rw [h,mem_insert,mem_range,Nat.lt_ceil,lt_div_iff₀ D.positive]

omit [IsGalois ℚ K] in
theorem outside_zero (D : Mesh) (x y : Prof K) (p : Nat.Primes)
    (hp : p ∉ contributing M D) : seriesPart T D x y p 0 = 0 := by
  rw [contributing_iff,not_or] at hp
  have h (r : ℕ) (_ : r ∈ range (D.M+1)) : slice T D x y p 0 r = 0 := by
    cases r with
    | zero => simp [slice,kernel,hp.1]
    | succ r =>
      have hpos := zero_lt_one.trans (Read366.pgt p)
      have hb : D.z D.N / (p.val:ℝ)^(r+1) ≤ D.z 0 := by
        rw [div_le_iff₀ (by positivity),mul_comm]
        exact (not_lt.mp hp.2).trans (mul_le_mul_of_nonneg_right
          (le_self_pow₀ (Read366.pgt p).le (by omega)) D.positive.le)
      simp [slice,Set.Ico_eq_empty_of_le hb]
  rw [seriesPart,sum_eq_zero h,mul_zero,mul_zero]

def netContact (D : Mesh) (x y : Prof K) :=
  ∑ p ∈ contributing M D, seriesPart T D x y p 0

theorem net_sum (hs : LabelProfile T x) (ht : LabelProfile T y)
    (hx : D.Step x) (hy : D.Step y) :
    HasSum (primeMix T D x y)
      (netContact T D x y + fieldDisc K * ((R2 (x+y) - R2 x - R2 y)/2)) := by
  have ha : HasSum (fun p => seriesPart T D x y p 0) (netContact T D x y) :=
    hasSum_sum_of_ne_finset_zero (fun p h => outside_zero T D x y p h)
  exact (ha.add ((delta_sum K).mul_right _)).congr_fun
    (fun p => off_disc T hs ht hx hy p)

def finitePair (D : Mesh) (x y : Prof K) :=
  (archMix T D x y + (B x*R y + B y*R x) / (Module.finrank ℚ K:ℝ) -
    netContact T D x y) / 2

theorem finite_eq (hs : LabelProfile T x) (ht : LabelProfile T y)
    (hx : D.Step x) (hy : D.Step y) :
    reflectedPair T D x y = finitePair T D x y := by
  rw [reflectedPair,finitePair,(net_sum T hs ht hx hy).tsum_eq]
  ring

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.contributing_iff
#print axioms Reflection.outside_zero
#print axioms Reflection.net_sum
#print axioms Reflection.finite_eq
