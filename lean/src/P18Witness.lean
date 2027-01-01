import P18Basic

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

variable {S A ι : Type} [CommRing S] [CommRing A] {m : ℕ}
variable [IsDomain A] [Fintype ι]
variable (ξ : ι → S) (θ : ι → S →+* A) (L : Col S m →ₗ[S] (ι → S))

/-- Clear all taps by a common multiple. The inverse change of coordinates
is made before clearing the diagonal. -/
theorem lift_shift (F : Col S m ≃ₗ[S] Col S m) (t : Fin m → S) (a : S)
    (ha : ∀ j, t j ∣ a) (v : Col S m) :
    ∃ c, F (taps t c) = a • v := by
  choose r hr using ha
  refine ⟨fun j => r j * F.symm v j,?_⟩
  rw [← F.apply_symm_apply v, F.symm_apply_apply, ← map_smul]
  apply congrArg F
  funext j
  change t j * (r j * F.symm v j) = a * F.symm v j
  rw [← mul_assoc, ← hr j]

/-- Keep a separate power per row of the other slots. Repeating a slot
can only increase its order and still gives nonzero evaluation at i. -/
theorem witness_shift (F : Col S m ≃ₗ[S] Col S m) (t : Fin m → S) (k : ι → ℕ) (i : ι)
    (ht : ∀ j, θ i (t j) ≠ 0)
    (sep : ∃ v, θ i (L v i) ≠ 0 ∧ ∀ j, j ≠ i → θ i (ξ j) = 0 → L v j = 0) :
    Witness ξ θ (shifted L F t) k i := by
  classical
  obtain ⟨v,hv,hkill⟩ := sep
  let J := Finset.univ.filter (fun j => θ i (ξ j) ≠ 0)
  let d := ∏ j, t j
  let e := ∏ j ∈ J, ξ j ^ k j
  let u := d * e
  have hu : θ i u ≠ 0 := by
    rw [show u = d*e from rfl, map_mul]
    apply mul_ne_zero
    · rw [show d = ∏ j, t j from rfl, map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => ht j)
    · unfold e
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      rw [map_pow]
      exact pow_ne_zero _ (Finset.mem_filter.mp hj).2
  have hd (j) : t j ∣ ξ i ^ k i * u :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem t (Finset.mem_univ j)) e) _
  obtain ⟨c,hc⟩ := lift_shift F t _ hd v
  have eq (j) : shifted L F t c j = ξ i ^ k i * u * L v j := by
    change L (F (taps t c)) j = _
    rw [hc,map_smul,Pi.smul_apply,smul_eq_mul]
  refine ⟨c,u * L v i,?_,(eq i).trans (mul_assoc ..),?_⟩
  · apply (req_zero ..).mpr
    intro j
    rw [eq]
    by_cases h : j = i
    · subst j
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    by_cases h0 : θ i (ξ j) = 0
    · rw [hkill j h h0,mul_zero]
      exact dvd_zero _
    have hj : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j,h0⟩
    have he : ξ j ^ k j ∣ e := Finset.dvd_prod_of_mem _ hj
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right he d) _) _
  · rw [map_mul]
    exact mul_ne_zero hu hv

end
end Erdos366.Layer
