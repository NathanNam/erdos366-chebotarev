import JetConcrete
import JetSplice

/-!
A finite direct sum has the sum of the refinement values. For a
presentation by cyclic pair quotients this yields the valuation formula,
independently of the chosen isomorphism or indexing of the summands.
-/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {p : Nat.Primes} (F : Fontaine p)

theorem sum_refined {ι : Type} [Fintype ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module F.A (M i)]
    (c : ι → ℝ) (h : ∀ i, Refined F (M i) (c i)) :
    Refined F (∀ i, M i) (∑ i, c i) := by
  revert M c
  refine Fintype.induction_empty_option (P := fun α => ∀ (N : α → Type)
    [∀ i, AddCommGroup (N i)] [∀ i, Module F.A (N i)] (d : α → ℝ),
    (∀ i, Refined F (N i) (d i)) → Refined F (∀ i, N i) (∑ i, d i)) ?_ ?_ ?_ ι
  · intro α β _ e ih M _ _ c h
    let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp c]
    exact refined_equiv F (LinearEquiv.piCongrLeft F.A M e)
      (ih (fun i => M (e i)) (fun i => c (e i)) (fun i => h (e i)))
  · intro M _ _ c _
    rw [Fintype.sum_empty]
    exact .zero _
  · intro α _ ih M _ _ c h
    rw [Fintype.sum_option]
    apply refined_equiv F (LinearEquiv.piOptionEquivProd F.A (M := M)).symm
    exact refined_exact F (LinearMap.inl ..) (LinearMap.snd ..)
      LinearMap.inl_injective (LinearMap.range_inl ..) LinearMap.snd_surjective (h none)
      (ih (fun i => M (some i)) (fun i => c (some i)) (fun i => h (some i)))

theorem sum_formula {ι : Type} [Fintype ι] {M : Type} [AddCommGroup M] [Module F.A M]
    (a : ι → F.A) (ha : ∀ i, a i ∈ F.T) (hne : ∀ i, a i ≠ 0)
    (e : M ≃ₗ[F.A] (∀ i, pairMod F (a i))) :
    length F M = ∑ i, ord p (F.θ (a i)) := by
  apply Sized.eq_length F
  apply refined_sized F
  apply refined_equiv F e.symm
  exact sum_refined F (fun i => pairMod F (a i)) (fun i => ord p (F.θ (a i)))
    (fun i => refined_pair F (ha i) (hne i))

end
end Global366.Jet.L62

#print axioms Global366.Jet.L62.sum_refined
#print axioms Global366.Jet.L62.sum_formula
