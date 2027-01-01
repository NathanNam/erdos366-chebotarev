import ChainEnd

/-! A diagonal change of units before the final block basis preserves
the level independence and all graded images of a chain. -/
namespace Global366.SlotEnergy.Component.Chain.Cert
open Matrix Submodule Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
  {M : Matrix I I K} {q o : I → ℕ} {σ : K →+* ℂ}
  (D : Cert M q o σ) {p : I → ℕ} {H : Matrix I I K}

theorem rescaled_det (hne : H.det ≠ 0) (r : I → K) (hr : ∀ i, r i ≠ 0) :
    (Matrix.diagonal r * H).det ≠ 0 := by
  rw [Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hr i) hne

include D in
theorem rescaled_free (hne : H.det ≠ 0) (r : I → K) (hr : ∀ i, r i ≠ 0) (k : ℕ) :
    LinearIndependent K (atLevel q (M * (Matrix.diagonal r * H)).row k) :=
  D.block_free (rescaled_det hne r hr) k

theorem rescaled_block (ht : ∀ i j, p i ≤ p j → (D.C * M) i j = if i = j then 1 else 0)
    (hb : ∀ i j, p i ≠ p j → H i j = 0) (hne : H.det ≠ 0)
    (r : I → K) (hr : ∀ i, r i ≠ 0) :
    Adapted p (M * (Matrix.diagonal r * H)).row q H.row o := by
  have hs : ∀ i j, p i ≠ p j → (Matrix.diagonal r * H) i j = 0 := by
    intro i j he
    rw [Matrix.diagonal_mul,hb i j he,mul_zero]
  have row_eq (i : I) : (Matrix.diagonal r * H).row i = r i • H.row i := by
    funext j
    exact Matrix.diagonal_mul r H i j
  intro k hk t
  rw [D.adapted_block ht hs (rescaled_det hne r hr) k hk t]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,hi,hj,rfl⟩
    rw [row_eq]
    exact Submodule.smul_mem _ _ (subset_span ⟨i,hi,hj,rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨i,hi,hj,rfl⟩
    have he : H.row i = (r i)⁻¹ • (Matrix.diagonal r * H).row i := by
      rw [row_eq,inv_smul_smul₀ (hr i)]
    rw [he]
    exact Submodule.smul_mem _ _ (subset_span ⟨i,hi,hj,rfl⟩)

end
end Global366.SlotEnergy.Component.Chain.Cert
open Global366.SlotEnergy.Component.Chain
#print axioms Cert.rescaled_det
#print axioms Cert.rescaled_free
#print axioms Cert.rescaled_block
