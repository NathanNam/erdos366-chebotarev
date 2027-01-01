import ProgTableInt

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

theorem diagonal_int (hx : TableStep M D X) (hy : TableStep M D Y) :
    IntegrableOn (fun v => diagonal M X Y v / v^2) (Set.Ico (1:ℝ) (D.z D.N)) := by
  have hd := average_int (M:=M) (fun a v => tableSample X (v/1) a * tableSample Y v a)
    (fun _ ha => cross_int hx hy (q:=1) zero_lt_one ha ha)
  have hi := ((hd.sub (independent_int hx hy (q:=1) zero_lt_one)).const_mul (Real.log M))
  simp only [div_one] at hi
  simp only [diagonal, mul_div_assoc (Real.log M), sub_div]
  exact IntegrableOn.mono_set hi (fun _ hv => zero_lt_one.trans_le hv.1)

theorem slice_zero_total (hm : M.Prime) (h : D.z 0 = 1) (X Y : Profile ℕ) :
    (∑ p ∈ contributing M D, Real.log p.val * tableSlice M D X Y p 0) =
      -(∫ v in Set.Ico (1:ℝ) (D.z D.N), diagonal M X Y v / v^2) := by
  let m : Nat.Primes := ⟨M,hm⟩
  have hm' : m ∈ contributing M D := (contributing_iff M D m).mpr (Or.inl rfl)
  rw [sum_eq_single_of_mem _ hm']
  · simp only [tableSlice,h,pow_zero,one_mul,div_one,m,kernel,ite_true,
      zero_mul,zero_sub,neg_div, integral_neg,mul_neg,diagonal,mul_div_assoc,integral_const_mul,
      tableSample]
  · intro p _ hp
    have hp' : p.val ≠ M := fun he => hp (Subtype.ext he)
    simp [tableSlice,kernel,hp']

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms diagonal_int
#print axioms slice_zero_total
