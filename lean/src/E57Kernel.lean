import E57Factors
namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {A : ClosedRing Y}
variable {F : Y → Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] [CompactSpace Y] in
theorem negative (hf : Mat A F) : Mat A (fun z => -(F z)) := by
  intro i j
  simpa using (ap_sub (ap_const 0) (hf i j))

theorem right_denom (hf : Mat A F) (hn : ∀ z, ‖F z‖ < 1)
    {C : Matrix n n ℂ} (hc : ‖C‖ < 1) :
    Mat A (fun z => (1 + C * F z)⁻¹) := by
  have h (z : Y) : ‖-(C * F z)‖ < 1 := by
    rw [norm_neg]
    exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hc.le
      (norm_nonneg _)).trans_lt (by rw [one_mul]; exact hn z))
  simpa only [sub_neg_eq_add] using mat_neumann (negative (mat_mul (mat_const C) hf)) h

variable [Fintype ι] (ρ : ι → ℝ) (e : n → ι)
variable {σ : R →+* ℂ} (hd : DenseRange σ)
variable [CompactSpace (↥(disk ρ))]

/-- Middle factor after extracting one left rotation. -/
def middle (C X Λ : Matrix n n ℂ) :=
  X * Λᵀ * (1 + C * (Λ * X * Λᵀ))⁻¹

theorem middle_mat {X : ↥(disk ρ) → Matrix n n ℂ}
    (hm : Mat (polyRing (disk ρ) σ hd) X) (hn : ∀ z, ‖X z‖ < 1)
    {C : Matrix n n ℂ} (hc : ‖C‖ < 1) :
    Mat (polyRing (disk ρ) σ hd)
      (fun z => middle C (X z) (rotateRow ρ e z.val)) := by
  have hr := row_mat ρ e (ap_coordinate (disk ρ) σ hd)
  have h := mat_mul (mat_mul hr hm) (mat_t hr)
  exact mat_mul (mat_mul hm (mat_t hr))
    (right_denom h (fun z => rotate_strict (hn z) (row_disk ρ e z.property).2) hc)

variable (ds : List (Node (ι → ℂ) n))
  (hds : ∀ d ∈ ds, ∃ j, d.rot = rotateRow ρ j)

include hds in
omit [CompactSpace (↥(disk ρ))] in
theorem rows_ok {z : ι → ℂ} (hz : z ∈ disk ρ) :
    ∀ d ∈ ds, Admissible d.rot z := by
  intro d h
  obtain ⟨j,hj⟩ := hds d h
  rw [hj]
  exact row_disk ρ j hz

include hds in
theorem middle_run {C : Matrix n n ℂ} (hc : ‖C‖ < 1) :
    Mat (polyRing (disk ρ) σ hd)
      (fun z => middle C (run 0 z.val ds).X (rotateRow ρ e z.val)) := by
  have h (z : disk ρ) := rows_ok ρ ds hds z.property
  have ha : ∀ d ∈ ds, Mat (polyRing (disk ρ) σ hd)
      (fun z => d.rot z.val) := by
    intro d hh
    obtain ⟨j,hj⟩ := hds d hh
    rw [hj]
    exact row_mat ρ j (ap_coordinate (disk ρ) σ hd)
  exact middle_mat ρ e hd (in_run 0 ds (fun z : disk ρ => z.val) ha
    (fun z => h z)).1 (fun z => (regular_run 0 (h z)).2.1.2) hc
end
end Erdos366.Edge
