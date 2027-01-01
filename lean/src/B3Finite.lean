import B3Select

namespace Erdos366.Prices.Body
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K X Y Z D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {W : Finset Plane → ℝ} {I : Type}

variable [Fintype X] [Finite Y] [Finite Z] (p : Price W v)
    (L : Layout Plane X) (R : Layout Plane Y) (Q : Layout Plane Z)
    {a : D → X} {S : D → X → K} {T : D → Y → K} {M : X × Y → K}

/-- The integral contraction has constant coefficient 1. -/
theorem finite_single [Fintype D] (h : Selects a S T M) (V : D → Z → K) :
    p.val (R.prod Q) (single T V) ≤
      p.val (L.prod Q) (single S V) + p.val (L.prod R) M := by
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract L (fun z => ((z.2,z.1.2),z.2,z.1.1))
    (fun _ => 1) ?_ (Layout.pure_const _ _) (by simp) ?_
  · intro s x y hxy
    exact ⟨⟨hxy.2,hxy.1.2⟩, hxy.2,hxy.1.1⟩
  · rintro ⟨y,z⟩
    simp only [single,tmul,mul_one,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    simp_rw [mul_right_comm (S d _) (V d z), h d]
    simp

theorem finite_words [Fintype I] {m : ℕ} (w : I → Fin m → D)
    (h : Selects a S T M) (V : I → Z → K) :
    p.val ((R.pow m).prod Q) (words w T V) ≤
      p.val ((L.pow m).prod Q) (words w S V) + m • p.val (L.prod R) M := by
  rw [← p.val_tpow, ← p.val_tmul]
  refine p.val_le_of_pull_contract (L.pow m)
    (fun z => ((z.2,z.1.2), fun j => (z.2 j, z.1.1 j)))
    (fun _ => 1) ?_ (Layout.pure_const _ _) (by simp) ?_
  · intro s x y hxy
    exact ⟨⟨hxy.2,hxy.1.2⟩, fun i => ⟨hxy.2 i,hxy.1.1 i⟩⟩
  · rintro ⟨y,z⟩
    simp only [words,tmul,tpow,tpi,mul_one,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    let u := fun j => a (w i j)
    rw [Finset.sum_eq_single u]
    · rw [mul_right_comm _ (V i z), ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [h, ite_eq_left (show u j = a (w i j) from rfl)]
    · intro x _ hx
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
      rw [mul_right_comm _ (V i z), ← Finset.prod_mul_distrib,
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h, ite_eq_right hj]), zero_mul]
    · simp


end
end Erdos366.Prices.Body
