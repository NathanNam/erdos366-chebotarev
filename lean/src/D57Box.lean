import B57Source
namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise Erdos366.Chain
  Erdos366.Head
open scoped Matrix.Norms.L2Operator
variable {ι n : Type} [Fintype n] [DecidableEq n] [Fintype ι]
variable (ρ : ι → ℝ) (T : Matrix n n ℂ) (bs : List (Link ι n))
  (e : n → ι) (μ : ℕ → n → ℂ)

theorem state_good {z : ι → ℂ} (hz : z ∈ disk ρ) (a : ℕ → n → ℂ) (u : n → ℂ) :
    Good (state ρ T bs e μ z a u) :=
  (target_regular (T *ᵥ u) (rows_ok ρ _ (circuit_rows ρ (a-μ) bs) hz)
    (row_disk ρ e hz)).2.1

/-- The unscaled matrix is analytic at each point of the parameter disk.
Its image is common to all choices of signals and tail. -/
theorem matrix_box :
    ∃ D : Set (Matrix n n ℂ), IsCompact D ∧ (∀ X ∈ D, ‖X‖ < 1) ∧
      ∀ z ∈ disk ρ, ∀ a u, (state ρ T bs e μ z a u).X ∈ D := by
  let X := fun z => (state ρ T bs e μ z 0 0).X
  have hc : ContinuousOn X (disk ρ) := by
    intro z hz
    exact (target_regular (T *ᵥ 0) (rows_ok ρ _ (circuit_rows ρ (0-μ) bs) hz)
      (row_disk ρ e hz)).2.2.1.continuousAt.continuousWithinAt
  refine ⟨X '' disk ρ,(disk_compact ρ).image_of_continuousOn hc,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (state_good ρ T bs e μ hz 0 0).2
  intro z hz a u
  refine ⟨z,hz,?_⟩
  simpa only [tensor, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul] using
    (restore_X ρ T bs e μ 0 z a u).symm

/-- The sup bound here uses the head scaling at zero, independently
of the scaling used later to measure entrywise errors. -/
theorem column_box (ha : Aligned ρ T bs) {H₀ : ℝ} (h : 0 ≤ H₀) :
    ∃ C : Set (n → ℂ), IsCompact C ∧ ∀ z ∈ disk ρ,
      ∀ a u, Inputs H₀ a u bs.length → (state ρ T bs e μ z a u).W ∈ C := by
  obtain ⟨H,hH,hb,hu⟩ := controls ρ T bs e μ 0 h
  let A := H * (H + Fintype.card n * H * H) + H
  refine ⟨Set.univ.pi (fun _ => Metric.closedBall 0 A),
    isCompact_univ_pi (fun _ => isCompact_closedBall _ _),?_⟩
  intro z hz a u hi i _
  rw [Metric.mem_closedBall,dist_zero_right]
  obtain ⟨hv,hR,_,hs⟩ := hu z hz
  have hv' := hs a u hi
  have hw := scaled ρ T bs e μ 0 ha hz a u
  rw [Real.exp_zero, Complex.ofReal_one, one_smul] at hw
  rw [hw]
  exact small_add (small_diagonal hH hv (small_add hv' (small_action hH hb hv'))) hR i

/-- A common compact set for all exact centered pairs on the disk.
The columns are allowed to vary in a full box, even off the signal grid. -/
theorem box (ha : Aligned ρ T bs) {H₀ : ℝ} (h : 0 ≤ H₀) :
    ∃ K : Set (Matrix n n ℂ × (n → ℂ)), IsCompact K ∧
      (∀ p ∈ K, ‖p.1‖ < 1) ∧ ∀ z ∈ disk ρ, ∀ a u, Inputs H₀ a u bs.length →
        let t := state ρ T bs e μ z a u
        (t.X, t.W) ∈ K := by
  obtain ⟨D,hD,hn,hX⟩ := matrix_box ρ T bs e μ
  obtain ⟨C,hC,hW⟩ := column_box ρ T bs e μ ha h
  exact ⟨D ×ˢ C,hD.prod hC,fun p hp => hn p.1 hp.1,
    fun z hz a u hi => ⟨hX z hz a u,hW z hz a u hi⟩⟩

end
end Erdos366.Score
