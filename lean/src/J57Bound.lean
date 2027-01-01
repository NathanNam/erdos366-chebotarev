import J57Link
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n Y : Type} [Fintype n]

/-- A single entry bound on a compact domain, uniform in the two
matrix indices. This also works with an empty column type. -/
theorem mat_bound [TopologicalSpace Y] [CompactSpace Y] {R : ClosedRing Y}
    {A : Y → Matrix n n ℂ} (h : Mat R A) :
    ∃ c : ℝ, ∀ z : Y, ∀ k i, ‖A z k i‖ ≤ c := by
  have hh (k i : n) := isCompact_univ.exists_bound_of_continuousOn (ap_cont (h k i)).continuousOn
  choose c hc using hh
  obtain ⟨m,hm⟩ := column_upper (fun p : n × n => c p.1 p.2)
  exact ⟨m,fun z k i => (hc k i z (Set.mem_univ _)).trans (hm (k,i))⟩

variable [DecidableEq n] [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)
variable (b : Link ι n) (bs : List (Link ι n))

/-- The exact suffix determines the three coefficients without any
choice of input or approximant. Use compactness before approximating. -/
theorem coeff_bound :
    ∃ V c : ℝ, 0 ≤ V ∧ 0 ≤ c ∧ ∀ z ∈ disk ρ,
      Small (z ∘ b.e) V ∧ Bound (exactCoeff ρ T b bs z) c := by
  let : CompactSpace (↥(disk ρ)) := isCompact_iff_compactSpace.mp (disk_compact ρ)
  have hd : DenseRange (RingHom.id ℂ) := denseRange_id
  let R := polyRing (disk ρ) (RingHom.id ℂ) hd
  have hx : ‖central b‖ < 1 := (node_factors b.gp b.ks b.pd b.gu b.gl).2.1
  have hm : Mat R (fun z => core ρ b.e (circuit ρ 0 bs) (central b) z.val) :=
    middle_run ρ b.e hd _ (circuit_rows ρ 0 bs) hx
  have hr := row_mat ρ b.e (ap_coordinate (disk ρ) (RingHom.id ℂ) hd)
  have hg := mat_mul (mat_const b.U) hr
  have hdg : Mat R (fun z => diagonal (z.val ∘ b.e)) := by
    intro k i
    by_cases h : k = i
    · subst k
      simp only [diagonal_apply_eq, Function.comp_apply]
      exact ap_coordinate (disk ρ) _ hd (b.e i)
    simp only [diagonal_apply_ne _ h]
    exact ap_const _
  have hA : Mat R (fun z => (exactCoeff ρ T b bs z.val).A) := by
    have h1 := mat_mul hg (mat_const (inlet T bs))
    have h2 := mat_mul (mat_mul (mat_mul hg (mat_mul hm (mat_const (central b)))) hr)
      (mat_const (inlet T bs))
    intro k i
    simp only [exactCoeff,transmission,Matrix.sub_apply]
    exact ap_sub (ap_sub (h1 k i) (h2 k i)) (hdg k i)
  have hP : Mat R (fun z => (exactCoeff ρ T b bs z.val).P) :=
    negative (mat_mul (mat_mul (mat_mul hg hm) (mat_const (central b))) (mat_const b.U⁻¹))
  have hQ : Mat R (fun z => (exactCoeff ρ T b bs z.val).Q) :=
    mat_mul (mat_mul hg hm) (mat_const ((b.U⁻¹).map star))
  obtain ⟨cA,ha⟩ := mat_bound hA
  obtain ⟨cP,hp⟩ := mat_bound hP
  obtain ⟨cQ,hq⟩ := mat_bound hQ
  obtain ⟨v,hv⟩ := column_upper (fun i => Real.exp (ρ (b.e i)))
  refine ⟨max 0 v,max 0 (max cA (max cP cQ)),le_max_left _ _,le_max_left _ _,?_⟩
  intro z hz
  constructor
  · intro i
    have h := hz (b.e i) (Set.mem_univ _)
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact (h.trans (hv i)).trans (le_max_right _ _)
  intro k i
  exact ⟨(ha ⟨z,hz⟩ k i).trans (le_max_of_le_right (le_max_left _ _)),
    (hp ⟨z,hz⟩ k i).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    (hq ⟨z,hz⟩ k i).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
end
end Erdos366.Chain

