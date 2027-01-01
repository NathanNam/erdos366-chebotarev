import L63End

/-! Spectral 6.18(a), 7771–7773. Obtain the integral separating column
from independence over the number field. The row index can be the
subtype of occurrences at one slot. -/
namespace Erdos366.Layer
open NumberField
noncomputable section
set_option autoImplicit false
variable {E : Type} [Field E] [NumberField E] {m : ℕ} {ι : Type}

/-- Rows may have arbitrary denominators. Only the separating vector
needs to lie in the ring of integers. -/
theorem separate_field (b : ι → Fin m → E) (hb : LinearIndependent E b) (i : ι) :
    ∃ v : Fin m → 𝓞 E, (∑ j, b i j * (v j : E)) ≠ 0 ∧
      ∀ h, h ≠ i → (∑ j, b h j * (v j : E)) = 0 := by
  obtain ⟨f, hfi, hfk⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (hb.notMem_span i) inferInstance
  have vanish (h : ι) (hh : h ≠ i) : f (b h) = 0 := by
    rw [← Submodule.mem_bot E, ← hfk]
    exact Submodule.mem_map.mpr ⟨b h, Submodule.subset_span ⟨h, hh, rfl⟩, rfl⟩
  let a : Fin m → E := fun j => f (fun k => if j = k then 1 else 0)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 E)) a
  have num (j : Fin m) : ∃ v : 𝓞 E, (v : E) = ((d.val : 𝓞 E) : E) * a j := by
    obtain ⟨v, hv⟩ := hd j
    rw [Algebra.smul_def] at hv
    exact ⟨v, hv⟩
  choose v hv using num
  have calc_dot (x : Fin m → E) :
      (∑ j, x j * (v j : E)) = (d.val : E) * f x := by
    rw [LinearMap.pi_apply_eq_sum_univ f x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hv j, mul_left_comm]
    rfl
  refine ⟨v, ?_, fun h hh => ?_⟩
  · rw [calc_dot]
    refine mul_ne_zero (fun he => nonZeroDivisors.ne_zero d.property ?_) hfi
    exact RingOfIntegers.coe_injective (he.trans (map_zero (algebraMap (𝓞 E) E)).symm)
  · rw [calc_dot, vanish h hh, mul_zero]

/-- Integral-row version at the selected slot. -/
theorem separate (b : ι → Fin m → 𝓞 E)
    (hb : LinearIndependent E (fun i j => (b i j : E))) (i : ι) :
    ∃ v : Fin m → 𝓞 E, (∑ j, b i j * v j) ≠ 0 ∧
      ∀ h, h ≠ i → (∑ j, b h j * v j) = 0 := by
  obtain ⟨v, hi, hv⟩ := separate_field _ hb i
  have eq (h : ι) : algebraMap (𝓞 E) E (∑ j, b h j * v j) =
      ∑ j, (b h j : E) * (v j : E) := by
    simp only [map_sum, map_mul]
  refine ⟨v, fun h => hi ?_, fun h hh => RingOfIntegers.coe_injective ?_⟩
  · rw [← eq i, h, map_zero]
  · rw [eq, map_zero]
    exact hv h hh
end
end Erdos366.Layer
