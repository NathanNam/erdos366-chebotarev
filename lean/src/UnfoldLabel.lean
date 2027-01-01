import UnfoldLabelPairs

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace Reflection
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

theorem band_kernel (T : Slots K M) (p : Nat.Primes) (N : ℕ) (X Y : Prof K)
    (x y : ℝ → ℕ → ℝ) (hx : ∀ g t, (X g t : ℝ) = x t (T.label g))
    (hy : ∀ g t, (Y g t : ℝ) = y t (T.label g)) (u : ℝ) :
    bandMix T p N X Y u = (Module.finrank ℚ K : ℝ) *
      ∑ r ∈ range N, ∑ i ∈ range (N-r), 1/(p.val:ℝ)^(i+r) *
        kernel M p (discShare K p) x y r ((p.val:ℝ)^i*u) := by
  have hX (i : Fin N) : sampleBand p N u X i =
      fun g => x ((p.val:ℝ)^i.val*u) (T.label g) := funext fun g => hx g _
  have hY (i : Fin N) : sampleBand p N u Y i =
      fun g => y ((p.val:ℝ)^i.val*u) (T.label g) := funext fun g => hy g _
  unfold bandMix formulaMix
  simp only [mul_sum]
  apply half_reindex
  · intro i j h
    simp only [localForm,ite_eq_left h,ite_eq_right (not_lt.mpr h.le), add_comm]
  · intro i j h
    have hh : i.val < j.val := h
    have hr : j.val-i.val ≠ 0 := by omega
    have he : (p.val:ℝ)^(j.val-i.val)*((p.val:ℝ)^i.val*u) = (p.val:ℝ)^j.val*u := by
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hh.le]
    simp only [localForm,ite_eq_left h,hX,hY,cross_labels T,sideCross,kernel,
      ite_eq_right hr,he,along,Nat.add_sub_of_le hh.le]
    ring
  · intro i
    simp only [localForm,lt_self_iff_false,ite_false,hX,hY,diag_labels T,sideDiag,kernel,
      ite_true,add_zero]
    simp only [mul_comm]

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.band_kernel
