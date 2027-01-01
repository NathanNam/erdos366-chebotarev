import SK163Balance

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Finset Erdos366.Skeleton.Prime
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

omit [IsGalois ℚ E] in
/-- The place weights for distinct labels add, including at ramified
primes where the entire coefficient vanishes. -/
theorem old_coefficient_sum (S : Finset (Gal(E/ℚ))) (p : ℕ) :
    coefficient S p = ∑ σ ∈ S, coefficient {σ} p := by
  unfold coefficient
  split
  · simp only [mem_singleton]
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_ite_eq]
  · simp only [sum_const_zero]

omit [IsGalois ℚ E] in
theorem old_class_conj_eq (σ τ : Gal(E/ℚ)) (h : IsConj σ τ) :
    oldClass σ = oldClass τ := by
  ext γ
  rw [oldClass_mem, oldClass_mem]
  exact ⟨h.symm.trans, h.trans⟩

/-- Windows 8438–8444, for arbitrary subsets of automorphisms.
No assumption of conjugation-invariance of the subset. -/
theorem old_coefficient_subset
    (S : Finset (Gal(E/ℚ))) (p : Nat.Primes)
    (w : PPlace E p.val)
    (hu : ∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1) :
    coefficient S p.val =
      ((S ∩ oldClass (frob w.val)).card : ℝ) / ((oldClass (frob w.val)).card : ℝ) := by
  rw [old_coefficient_sum]
  calc
    _ = ∑ σ ∈ S, if σ ∈ oldClass (frob w.val) then
          1 / ((oldClass (frob w.val)).card : ℝ) else 0 := by
      refine sum_congr rfl fun σ _ => ?_
      simp only [old_coefficient_class σ p, oldClassPrime_iff σ p hu w, oldClass_mem]
      by_cases hc : IsConj σ (frob w.val)
      · rw [ite_eq_left hc, ite_eq_left hc.symm, old_class_conj_eq σ _ hc]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.symm)]
    _ = _ := by
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

omit [IsGalois ℚ E] in
/-- Summing the class ratios against the class densities gives |S|/[E:ℚ]. -/
theorem old_subset_density (S : Finset (Gal(E/ℚ))) :
    (∑ C ∈ univ.image (oldClass (E := E)),
      ((S ∩ C).card : ℝ) / C.card * ((C.card : ℝ) / Module.finrank ℚ E)) =
      (S.card : ℝ) / Module.finrank ℚ E := by
  let T := univ.image (oldClass (E := E))
  have h (C : Finset (Gal(E/ℚ))) (hc : C ∈ T) (σ : Gal(E/ℚ)) :
      σ ∈ C ↔ oldClass σ = C := by
    obtain ⟨τ, _, rfl⟩ := mem_image.mp hc
    exact ⟨fun hs => old_class_conj_eq σ τ ((oldClass_mem τ σ).mp hs).symm,
      fun he => he ▸ (oldClass_mem σ σ).mpr (IsConj.refl σ)⟩
  calc
    _ = (∑ C ∈ T, ∑ σ ∈ S, if oldClass σ = C then (1:ℝ) else 0) /
        Module.finrank ℚ E := by
      rw [sum_div]
      refine sum_congr rfl fun C hc => ?_
      have hpos : 0 < (C.card : ℝ) := by
        obtain ⟨τ, _, rfl⟩ := mem_image.mp hc
        exact oldClass_pos τ
      simp_rw [← h C hc]
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one,
        ← mul_div_assoc, div_mul_cancel₀ _ hpos.ne']
    _ = _ := by
      rw [sum_comm]
      have ht (σ : Gal(E/ℚ)) : oldClass σ ∈ T := mem_image_of_mem _ (mem_univ _)
      simp [sum_ite_eq, ht]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_coefficient_sum
#print axioms Erdos366.Skeleton.Neutral.old_class_conj_eq
#print axioms Erdos366.Skeleton.Neutral.old_coefficient_subset
#print axioms Erdos366.Skeleton.Neutral.old_subset_density
