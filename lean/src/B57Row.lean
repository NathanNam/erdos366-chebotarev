import B57Base
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable (ρ : ι → ℝ) (e : n → ι) (c : ℝ) (L : Matrix n n ℂ) (l : n → ℝ)

def Layout : Prop :=
  Function.Injective l ∧ (∀ i j, L i j ≠ 0 → l j ≤ l i) ∧
    ∀ i, (Real.exp (ρ (e i)) : ℂ) = (Real.exp c : ℂ) * L i i

def normalized : Matrix n n ℂ :=
  diagonal (fun i => (Real.exp c : ℂ) * scale ρ e i) * L - 1

def ordered (B : Matrix n n R) : Prop := ∀ i j, B i j ≠ 0 → l j < l i

omit [Fintype n] [DecidableEq n] in
theorem diagonal_factor (h : Layout ρ e c L l) (i : n) :
    (Real.exp c : ℂ) * scale ρ e i * L i i = 1 := by
  rw [scale, mul_right_comm, ← h.2.2 i, mul_inv_cancel₀]
  exact_mod_cast (Real.exp_pos _).ne'

theorem row_order (h : Layout ρ e c L l) : ordered l (normalized ρ e c L) := by
  intro i j hij
  rw [normalized, Matrix.sub_apply, diagonal_mul, Matrix.one_apply] at hij
  by_cases he : i = j
  · subst j
    exact (hij (by rw [diagonal_factor ρ e c L l h, ite_eq_left rfl, sub_self])).elim
  have hl : L i j ≠ 0 := fun h0 => hij (by simp [he,h0])
  exact lt_of_le_of_ne (h.2.1 i j hl) (fun eq => he (h.1 eq.symm))

theorem row_ratio (h : Layout ρ e c L l) {i j : n} (hne : i ≠ j) :
    normalized ρ e c L i j = L i j / L i i := by
  have ht := diagonal_factor ρ e c L l h i
  have hn : L i i ≠ 0 := by intro hz; simp [hz] at ht
  rw [normalized,Matrix.sub_apply,diagonal_mul,Matrix.one_apply,ite_eq_right hne,sub_zero,
    eq_div_iff hn,mul_right_comm,ht,one_mul]

omit [Fintype n] [DecidableEq n] in
theorem choose_rows (σ : R →+* ℂ) (hd : DenseRange σ) {B : Matrix n n ℂ}
    (hb : ordered l B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B' : Matrix n n R, ordered l B' ∧ ∀ i j, ‖σ (B' i j) - B i j‖ < δ := by
  have aux (i j : n) : ∃ b : R, (b ≠ 0 → l j < l i) ∧ ‖σ b - B i j‖ < δ := by
    by_cases h : B i j = 0
    · exact ⟨0,by simp,by simpa [h] using hδ⟩
    obtain ⟨_,⟨b,rfl⟩,h'⟩ := Metric.mem_closure_iff.mp (hd (B i j)) δ hδ
    exact ⟨b,fun _ => hb i j h,by rwa [dist_comm,dist_eq_norm] at h'⟩
  choose b h using aux
  exact ⟨Matrix.of b,fun i j => (h i j).1,fun i j => (h i j).2⟩

variable [Fintype ι]

theorem row_identity (z : ι → ℂ) (s : n → ℂ) :
    (Real.exp c : ℂ) • (rotateRow ρ e z *ᵥ (L *ᵥ s)) =
      diagonal (z ∘ e) *ᵥ (s + normalized ρ e c L *ᵥ s) := by
  rw [rotation,normalized,sub_mulVec,one_mulVec,add_sub_cancel,← mulVec_mulVec]
  funext i
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  ring
end
end Erdos366.Head
