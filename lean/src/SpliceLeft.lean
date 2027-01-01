import SpliceCorrect

/-! Multiplication by a nonzero scalar on each whole input row
preserves its support in the active family and every level span. -/
namespace Global366.SlotEnergy.Component.Splice
open Submodule
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {I K : Type} [Field K] [Fintype I] {M H : Matrix I I K}
  {q o p : I → ℕ} {k : ℕ}

omit [Fintype I] in
theorem left_free (s : I → K) (hs : ∀ i, s i ≠ 0)
    (h : LinearIndependent K (atLevel q M.row k)) :
    LinearIndependent K (atLevel q (fun i => s i • M.row i) k) := by
  exact h.units_smul (fun i => Units.mk0 (s i.val) (hs i.val))

omit [Fintype I] in
theorem left_adapted (s : I → K) (hs : ∀ i, s i ≠ 0)
    (h : Adapted p M.row q H.row o) :
    Adapted p (fun i => s i • M.row i) q H.row o := by
  intro k hk t
  have he : level K (fun i => s i • M.row i) q k = level K M.row q k := by
    unfold level
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.smul_mem _ (s i.val) (subset_span (Set.mem_range_self i))
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hv : s i.val • M.row i.val ∈
          span K (Set.range (atLevel q (fun j => s j • M.row j) k)) :=
        subset_span ⟨i,rfl⟩
      have hw := Submodule.smul_mem _ (s i.val)⁻¹ hv
      rw [inv_smul_smul₀ (hs i.val)] at hw
      exact hw
  rw [he]
  exact h k hk t

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms left_free
#print axioms left_adapted
