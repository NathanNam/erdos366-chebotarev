import SK139DepthReverse
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open InnerProductSpace

variable {J : Type} [Fintype J]

/-- For nonzero orthogonal rows, a linear combination controls the length
of each individual summand, even when the row lengths are very unequal. -/
theorem orthoBound186 (u : Fin N → EuclideanSpace ℂ J)
    (ho : ∀ i j, i ≠ j → inner ℂ (u i) (u j) = 0) (hp : ∀ i, 0 < ‖u i‖)
    (c : Fin N → ℂ) (j : Fin N) :
    ‖c j‖ * ‖u j‖ ≤ ‖∑ k, c k • u k‖ := by
  have eq : inner ℂ (u j) (∑ k, c k • u k) =
      c j * inner ℂ (u j) (u j) := by
    rw [inner_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),inner_smul_right]
    intro k _ hk
    rw [inner_smul_right,ho j k hk.symm,mul_zero]
  have h := norm_inner_le_norm (𝕜 := ℂ) (u j) (∑ k, c k • u k)
  rw [eq,norm_mul,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_pos (hp j)] at h
  apply le_of_mul_le_mul_left _ (hp j)
  calc
    _ = ‖c j‖ * ‖u j‖ ^ 2 := by ring
    _ ≤ _ := h

/-- A pointwise relative perturbation gives a relative perturbation
bound for every linear combination, without a condition number. -/
theorem sumError186 (u v : Fin N → EuclideanSpace ℂ J)
    (ho : ∀ i j, i ≠ j → inner ℂ (u i) (u j) = 0) (hp : ∀ i, 0 < ‖u i‖)
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ i, ‖v i - u i‖ ≤ δ * ‖u i‖) (c : Fin N → ℂ) :
    ‖(∑ j, c j • v j) - ∑ j, c j • u j‖ ≤ (N:ℝ) * δ * ‖∑ j, c j • u j‖ := by
  let w := ∑ j, c j • u j
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖c j • v j - c j • u j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin N, δ * ‖w‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← smul_sub,norm_smul]
      calc
        _ ≤ ‖c j‖ * (δ * ‖u j‖) := mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)
        _ = δ * (‖c j‖ * ‖u j‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (orthoBound186 u ho hp c j) hd
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

/-- The unit coefficient of row i gives a lower bound for the perturbed
combination. A nonpositive lower bound needs no smallness assumption. -/
theorem sumLower186 (u v : Fin N → EuclideanSpace ℂ J)
    (ho : ∀ i j, i ≠ j → inner ℂ (u i) (u j) = 0) (hp : ∀ i, 0 < ‖u i‖)
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ i, ‖v i - u i‖ ≤ δ * ‖u i‖)
    (c : Fin N → ℂ) (i : Fin N) (hc : c i = 1) :
    (1 - (N:ℝ) * δ) * ‖u i‖ ≤ ‖∑ j, c j • v j‖ := by
  rcases le_total (1 - (N:ℝ) * δ) 0 with hw | hw
  · exact (mul_nonpos_of_nonpos_of_nonneg hw (norm_nonneg _)).trans (norm_nonneg _)
  have hu := orthoBound186 u ho hp c i
  rw [hc,norm_one,one_mul] at hu
  let U := ∑ j, c j • u j
  let V := ∑ j, c j • v j
  have h := norm_sub_le V (V - U)
  rw [sub_sub_cancel] at h
  have he' : ‖V - U‖ ≤ (N:ℝ) * δ * ‖U‖ := sumError186 u v ho hp hd he c
  refine (mul_le_mul_of_nonneg_left hu hw).trans ?_
  change (1 - (N:ℝ) * δ) * ‖U‖ ≤ ‖V‖
  linarith only [h,he']

omit [Fintype J] in
/-- A representative of the reverse quotient is a combination with
the distinguished coefficient equal to one. -/
theorem reverseCoeff186 (v : Fin N → EuclideanSpace ℂ J) (i : Fin N)
    (x : EuclideanSpace ℂ J) (hx : x ∈ Submodule.span ℂ {z | ∃ j, i < j ∧ z = v j}) :
    ∃ c : Fin N → ℂ, c i = 1 ∧ (∑ j, c j • v j) = v i - x := by
  have hs : {z | ∃ j, i < j ∧ z = v j} =
      v '' (↑(Finset.Ioi i) : Set (Fin N)) := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_image,Finset.mem_coe,Finset.mem_Ioi,eq_comm (a := z)]
  rw [hs] at hx
  obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp hx
  let d (j : Fin N) := if i = j then (1:ℂ) else 0
  let w (j : Fin N) := if i < j then a j else 0
  have hd : ∑ j, d j • v j = v i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [d]
    · intro j _ h
      simp [d,h.symm]
  have hw : ∑ j, w j • v j = x := by
    rw [← ha,← Finset.sum_subset (Finset.subset_univ (Finset.Ioi i))
      (f := fun j => w j • v j)]
    · exact Finset.sum_congr rfl fun j hj => by rw [show w j = a j from ite_eq_left (Finset.mem_Ioi.mp hj)]
    · intro j _ hj
      rw [show w j = 0 from ite_eq_right (fun h => hj (Finset.mem_Ioi.mpr h)),zero_smul]
  refine ⟨fun j => d j - w j,?_,?_⟩
  · simp [d,w]
  · simp only [sub_smul,Finset.sum_sub_distrib,hd,hw]

/-- Bounds on every reverse quotient length after relative perturbation
of an orthogonal family. This applies also to the last row, whose tail
is the zero subspace. -/
theorem perturb186 (u v : Fin N → EuclideanSpace ℂ J)
    (ho : ∀ i j, i ≠ j → inner ℂ (u i) (u j) = 0) (hp : ∀ i, 0 < ‖u i‖)
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ i, ‖v i - u i‖ ≤ δ * ‖u i‖) (i : Fin N) :
    let d := Metric.infDist (v i) (Submodule.span ℂ {z | ∃ j, i < j ∧ z = v j} :
      Set (EuclideanSpace ℂ J))
    (1 - (N:ℝ) * δ) * ‖u i‖ ≤ d ∧ d ≤ (1 + δ) * ‖u i‖ := by
  intro d
  let W := Submodule.span ℂ {z | ∃ j, i < j ∧ z = v j}
  have h0 : (0 : EuclideanSpace ℂ J) ∈ (W : Set _) := W.zero_mem
  constructor
  · refine (Metric.le_infDist (x := v i) (s := (W : Set (EuclideanSpace ℂ J))) ⟨0,h0⟩).mpr ?_
    intro x hx
    obtain ⟨c,hc,heq⟩ := reverseCoeff186 v i x hx
    rw [dist_eq_norm,← heq]
    exact sumLower186 u v ho hp hd he c i hc
  · refine le_trans (Metric.infDist_le_dist_of_mem h0) ?_
    rw [dist_zero_right]
    have h := norm_add_le (v i - u i) (u i)
    rw [sub_add_cancel] at h
    linarith only [he i,h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orthoBound186
#print axioms Erdos366.Skeleton.Neutral.sumError186
#print axioms Erdos366.Skeleton.Neutral.sumLower186
#print axioms Erdos366.Skeleton.Neutral.reverseCoeff186
#print axioms Erdos366.Skeleton.Neutral.perturb186
