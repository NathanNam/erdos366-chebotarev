import DA12Scale

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

def strideSize (k h : ℕ) (L : ℝ) :=
  let D := h*k.factorial
  D * ⌈L^8 / (mesh L*D)⌉₊

theorem stride_size {k h : ℕ} (L : ℝ) (hh : 0 < h) :
    h ∣ strideSize k h L ∧ k.factorial ∣ strideSize k h L ∧
    L^8 ≤ mesh L * (strideSize k h L:ℝ) ∧
      mesh L * (strideSize k h L:ℝ) ≤ L^8 + mesh L*h*k.factorial := by
  have hp := Nat.factorial_pos k
  let D := h*k.factorial
  have ht := mesh_pos L
  have hd : 0 < mesh L*D := by unfold D; positivity
  have lo := (div_le_iff₀ hd).mp (Nat.le_ceil (L^8 / (mesh L*D)))
  have hi := Nat.ceil_lt_add_one (div_nonneg (by positivity : 0 ≤ L^8) hd.le)
  have hi' := (lt_div_iff₀ hd).mp (sub_lt_iff_lt_add.mpr hi)
  unfold strideSize
  dsimp only
  refine ⟨(dvd_mul_right h k.factorial).trans (dvd_mul_right D _),
    (dvd_mul_left k.factorial h).trans (dvd_mul_right D _),?_⟩
  rw [Nat.cast_mul]

  have d : (D:ℝ) = h * (k.factorial:ℝ) := by exact Nat.cast_mul _ _
  constructor
  · linarith only [lo]
  · rw [mul_assoc (mesh L) (h:ℝ),← d]
    linarith only [hi']

def target (k : ℕ) (G L : ℝ) : Circles k → ℝ
  | none => G^6
  | some s => ((s.val:ℝ)+1)*L^8

/-- Every grid period is between its main term and that term plus one.
This choice is made before the true prime logarithms are selected. -/
theorem targets (k : ℕ) {G L : ℝ} (g : exp L = G) (large : 10 ≤ L)
    (hk : (k:ℝ)+1 ≤ G) (hf : (k.factorial:ℝ) ≤ G) :
    ∃ m : Circles k → ℕ, (∀ i, 0 < m i) ∧
      (Pairwise fun i j => Nat.Coprime (m i) (m j)) ∧
      ∀ i, target k G L i ≤ mesh L*m i ∧ mesh L*m i ≤ target k G L i+1 := by
  have hg : 1 ≤ G := by linarith only [hk,Nat.cast_nonneg (α := ℝ) k]
  let h := ⌈high L⌉₊
  let N := strideSize k h L
  have ht := mesh_pos L
  obtain ⟨hh,small,cl,ch⟩ := large_circle g large hg
  obtain ⟨dh,dk,lo,hi⟩ := stride_size (k:=k) L hh
  refine ⟨moduli k h N,moduli_pos hh,coprime_family dh dk,?_⟩
  rintro (_|s)
  · simp only [target,moduli,Nat.cast_pow]
    exact ⟨cl,ch⟩
  · have sz : (s.val:ℝ)+1 ≤ G := le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ s.isLt) : (s.val:ℝ)+1 ≤ ↑k+1) hk
    have b : (s.val+1:ℝ) * k.factorial ≤ G^2 := by
      rw [sq]
      exact mul_le_mul sz hf (by positivity) (by linarith only [hg])
    have aux := mul_le_mul_of_nonneg_left b (show 0 ≤ 5*mesh L*↑h by positivity)
    have z : mesh L ≤ 1/100 := by
      unfold mesh
      exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) (by norm_num)
    simp only [target,moduli,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    have w := show 0 ≤ (s.val:ℝ)+1 by positivity
    dsimp only [N,h] at aux ⊢
    constructor
    · linarith only [mul_le_mul_of_nonneg_left lo w,ht]
    · linarith only [mul_le_mul_of_nonneg_left hi w,z,aux,small]

end
end Erdos366.Phases
