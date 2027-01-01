import N57TracePair
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
variable {ι n : Type} [DecidableEq ι] [Fintype ι] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem trace_expand (G : Matrix n n ℂ) (u v : n → ℂ) :
    u ⬝ᵥ G *ᵥ v = ∑ i, ∑ j, G i j * (u i * v j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq n] in
theorem trace_sum {α : Type} [Fintype α] (f : α → n → ℂ) :
    mean (fun a => ∑ i, f a i) = ∑ i, mean (fun a => f a i) := by
  simp only [mean,← Finset.mul_sum]
  rw [Finset.sum_comm]

variable {k : n → ι}

theorem trace_herm (G : Matrix n n ℂ) (a : n → ℂ) (hk : Function.Injective k) :
    prodMean fourth (fun x => star (a + x ∘ k) ⬝ᵥ G *ᵥ (a + x ∘ k)) =
      star a ⬝ᵥ G *ᵥ a + G.trace := by
  simp only [prodMean,trace_expand,Pi.star_apply,Pi.add_apply,Function.comp_apply,trace_sum,
    mean_scale,trace_cov_shift,hk.eq_iff]
  simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Matrix.trace,diag_apply]

omit [DecidableEq n] in
theorem trace_sym (K : Matrix n n ℂ) (a : n → ℂ) (k : n → ι) :
    prodMean fourth (fun x => (a + x ∘ k) ⬝ᵥ K *ᵥ (a + x ∘ k)) = a ⬝ᵥ K *ᵥ a := by
  simp only [prodMean,trace_expand,Pi.add_apply,Function.comp_apply,trace_sum,
    mean_scale,trace_cross_shift]

/-- Spectral 4294–4304. The real part gives the Hermitian minus symmetric
node value, including the diagonal noise contribution. -/
theorem trace_node (G K : Matrix n n ℂ) (a : n → ℂ) (hk : Function.Injective k) :
    prodMean fourth (fun x => star (a + x ∘ k) ⬝ᵥ G *ᵥ (a + x ∘ k) -
      (a + x ∘ k) ⬝ᵥ K *ᵥ (a + x ∘ k)) =
      star a ⬝ᵥ G *ᵥ a - a ⬝ᵥ K *ᵥ a + G.trace := by
  have h := trace_herm G a hk
  have s := trace_sym K a k
  unfold prodMean at h s ⊢
  rw [mean_sub,h,s]
  abel

theorem trace_tail (L : Matrix n n ℂ) (hk : Function.Injective k) :
    prodMean fourth (fun x => star (L *ᵥ (x ∘ k)) ⬝ᵥ L *ᵥ (x ∘ k)) =
      (Lᴴ * L).trace := by
  have h := trace_herm (Lᴴ * L) 0 hk
  simpa only [zero_add, star_zero, dotProduct_zero, ← mulVec_mulVec, dotProduct_mulVec,
    star_mulVec] using h

end
end Erdos366.Noise
