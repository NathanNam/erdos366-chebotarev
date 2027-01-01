import AN76Bound

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Finset
open scoped Classical
variable {ι X Y : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]

/-- Subadditivity without any independence between components.
Evaluate the product code of the actual marginal laws. -/
theorem joint_le (f : X → ι → Y) :
    entropy f ≤ ∑ i, entropy (fun w => f w i) := by
  let g := fun i w => f w i
  let T := fun i => univ.image (g i)
  let c := fun (z : ι → Y) => ∑ i, -Real.log (mass (g i) (z i))
  have hs : ∀ s : Finset (ι → Y), (s : Set (ι → Y)) ⊆ Set.range f → s ⊆ Fintype.piFinset T := by
    intro s h z hz
    obtain ⟨a,rfl⟩ := h hz
    exact Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem (g i) (mem_univ a))
  have hk (s : Finset (ι → Y)) (h : (s : Set _) ⊆ Set.range f) : ∑ z ∈ s, Real.exp (-c z) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (hs s h) (fun w _ _ => (Real.exp_pos (-c w)).le)).trans ?_
    simp only [c,← sum_neg_distrib,Real.exp_sum]
    rw [← prod_univ_sum T (fun i y => Real.exp (-(-Real.log (mass (g i) y))))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (fun i _ => shannon_code (g i) (T i) (by simp [T]))
  refine (entropy_le f c (hk _ (by simp))).trans_eq ?_
  unfold mean
  dsimp only [c]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro i _
  simpa only [tsum_fintype,Nat.card_eq_fintype_card] using shannon_length (g i)

variable {S B : ℝ} {r : ℕ} (x : X → ι → ℤ)

theorem entropy_chain (hS : Real.log 2 ≤ S) (hm : Real.exp (B+S) ≤ (modulus r : ℝ))
    (hx : ∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp B) :
    entropy (vector r x) ≤ ∑ i, entropy (fun w => vector r x w i) ∧
    (∑ i, entropy (fun w => vector r x w i)) ≤
      (Fintype.card ι : ℝ) * ((1+S+Real.log 2)*Real.exp (-S)) := by
  refine ⟨joint_le _,?_⟩
  have hc (i : ι) : entropy (fun w => vector r x w i) ≤ (1+S+Real.log 2)*Real.exp (-S) := by
    refine (entropy_le _ (length S) ?_).trans (unit_charge x hS hm hx i)
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le))
      (kraft_one S r)
    intro z hz
    simp only [mem_image] at hz
    obtain ⟨w,_,rfl⟩ := hz
    simpa only [alphabet,mem_insert,mem_singleton,vector] using
      support (x w.1 i) (fits hS hm _ (hx w.1 i)).1 (w.2.1 i)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => hc i)

end
end Erdos366.Carry
