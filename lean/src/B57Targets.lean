import B57Center
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise Erdos366.Chain
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Fintype ι]
variable (ρ : ι → ℝ) (T : Matrix n n ℂ) (bs : List (Link ι n))
  (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)

/-- Both targets use only a fixed zero-tail run and the last rotation. -/
theorem target_ap [CompactSpace (↥(disk ρ))] (σ : R →+* ℂ) (hd : DenseRange σ) :
    Vec (polyRing (disk ρ) σ hd) (fun z => offset ρ T bs e μ c z.val) ∧
    Mat (polyRing (disk ρ) σ hd) (fun z => tensor ρ T bs e μ c z.val) := by
  let A := polyRing (disk ρ) σ hd
  let ds := circuit ρ (0-μ) bs
  have hm : ∀ d ∈ ds, Mat A (fun z => d.rot z.val) := by
    intro d hd'
    obtain ⟨j,hj⟩ := circuit_rows ρ (0-μ) bs d hd'
    rw [hj]
    exact row_mat ρ j (ap_coordinate (disk ρ) σ hd)
  have hr : InRing A (fun z => state ρ T bs e μ z.val 0 0) :=
    in_turn (in_run (T *ᵥ 0) ds (fun z : disk ρ => z.val) hm
      (fun z => rows_ok ρ ds (circuit_rows ρ (0-μ) bs) z.property))
      (row_mat ρ e (ap_coordinate (disk ρ) σ hd))
  exact ⟨fun i => ap_mul (ap_const (Real.exp c : ℂ)) (hr.2.1 i),
    fun i j => ap_mul (ap_const (Real.exp (2*c) : ℂ)) (hr.1 i j)⟩

theorem target_zero :
    offset ρ T bs e μ c 0 = 0 ∧ tensor ρ T bs e μ c 0 = 0 := by
  simp only [offset,tensor,state,target,turned,row_zero,zero_mulVec,zero_mul,smul_zero,and_self]

theorem tensor_symm {z : ι → ℂ} (hz : z ∈ disk ρ) :
    (tensor ρ T bs e μ c z).IsSymm := by
  have h : (state ρ T bs e μ z 0 0).X.IsSymm :=
    (target_regular (T *ᵥ 0) (rows_ok ρ _ (circuit_rows ρ (0-μ) bs) hz)
      (row_disk ρ e hz)).2.1.1
  rw [tensor, IsSymm, transpose_smul, h.eq]

theorem target_bound :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ z ∈ disk ρ, Small (offset ρ T bs e μ c z) H ∧
      ∀ i j, ‖tensor ρ T bs e μ c z i j‖ ≤ H := by
  let : CompactSpace (↥(disk ρ)) := isCompact_iff_compactSpace.mp (disk_compact ρ)
  obtain ⟨hv,hm⟩ := target_ap ρ T bs e μ c (RingHom.id ℂ) denseRange_id
  have h (i : n) := isCompact_univ.exists_bound_of_continuousOn (ap_cont (hv i)).continuousOn
  choose d hd using h
  obtain ⟨H,hH⟩ := column_upper d
  obtain ⟨M,hM⟩ := mat_bound hm
  refine ⟨max 0 (max H M),le_max_left _ _,?_⟩
  intro z hz
  refine ⟨fun i => ?_,fun i j => (hM ⟨z,hz⟩ i j).trans (le_max_of_le_right (le_max_right _ _))⟩
  exact (hd i ⟨z,hz⟩ (Set.mem_univ _)).trans ((hH i).trans (le_max_of_le_right (le_max_left _ _)))

end
end Erdos366.Head

