import V57Matrix
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {X : Type} [TopologicalSpace X] {A : ClosedRing X}
variable {f g : X → ℂ}
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
variable {n : Type} {m l : X → Matrix n n ℂ} {u v : X → n → ℂ}

variable [CompactSpace X] [Fintype n] [DecidableEq n]

/-- A closed ring containing the matrix entries contains the entries
of their Neumann sum, with the sup of the Euclidean operator norm. -/
theorem mat_series (U : C(X,Matrix n n ℂ)) (hu : Mat A U) (h : ‖U‖ < 1) :
    Mat A (fun x => (∑' k : ℕ, U^k) x) := by
  intro i j
  let p : C(Matrix n n ℂ,ℂ) := ⟨fun a => a i j, continuous_id.matrix_elem _ _⟩
  have ht := (summable_geometric_of_norm_lt_one h).hasSum
  change Ap A (fun x => (p.comp (∑' k : ℕ, U^k)) x)
  apply ap_mem.mpr
  apply A.closed.mem_of_tendsto ((p.continuous_postcomp.tendsto _).comp ht)
  filter_upwards with s
  change p.comp (∑ k ∈ s, U^k) ∈ A.sub
  apply ap_mem.mp
  have he : (fun x => p.comp (∑ k ∈ s, U^k) x) = fun x => ∑ k ∈ s, ((U x)^k) i j := by
    funext x
    simp only [p,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      ContinuousMap.sum_apply,ContinuousMap.pow_apply,Matrix.sum_apply]
  rw [he]
  exact ap_sum (a := fun k x => ((U x)^k) i j) s fun k => mat_pow hu k i j

theorem mat_neumann (hm : Mat A m) (hn : ∀ x, ‖m x‖ < 1) :
    Mat A (fun x => (1 - m x)⁻¹) := by
  let U : C(X,Matrix n n ℂ) := ⟨m,continuous_matrix fun i j => ap_cont (hm i j)⟩
  have ht : ‖U‖ < 1 := (U.norm_lt_iff zero_lt_one).mpr hn
  have e : (fun x => (1 - m x)⁻¹) = (fun x => (∑' k : ℕ, U^k) x) := by
    funext x
    apply Matrix.inv_eq_right_inv
    exact DFunLike.congr_fun (mul_neg_geom_series U ht) x
  rw [e]
  exact mat_series U hm ht

theorem mat_denom (hm : Mat A m) (hn : ∀ x, ‖m x‖ < 1)
    {B : Matrix n n ℂ} (hb : ‖B‖ < 1) : Mat A (fun x => (denom (m x) B)⁻¹) := by
  have ht : Mat A (fun x => -(m x * B)) := by
    intro i j
    simpa using (ap_sub (ap_const 0) (mat_mul hm (mat_const B) i j))
  have h (x : X) : ‖-(m x * B)‖ < 1 := by
    rw [norm_neg]
    exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hb.le
      (norm_nonneg _)).trans_lt (by rw [mul_one]; exact hn x))
  simpa only [sub_neg_eq_add,denom] using mat_neumann ht h

end
end Erdos366.Phase
