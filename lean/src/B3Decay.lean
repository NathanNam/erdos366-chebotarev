import B3Bound

namespace Erdos366.Prices.Body
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K X Y Z D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {W : Finset Plane → ℝ} {I : Type}

namespace Cuts
variable {C : Cuts X} {E : Cuts Y}

theorem Decay.uniform [Fintype I] [Nonempty I] {T : I → X → K}
    (h : ∀ i, C.Decay v (T i)) :
    ∃ e : ℝ, 0 < e ∧ ∃ b : ℝ, ∀ i x, v (T i x) ≤ Real.exp (b - e * C.size x) := by
  unfold Decay at h
  choose e he b hb using h
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  exact ⟨e i, he i, b j, fun k x => (hb k x).trans (Real.exp_le_exp.mpr
    (sub_le_sub (hj k (Finset.mem_univ _))
      (mul_le_mul_of_nonneg_right (hi k (Finset.mem_univ _)) (C.nn x))))⟩

theorem Decay.mul {T : X → K} {U : Y → K} (ht : C.Decay v T) (hu : E.Decay v U) :
    (C.prod E).Decay v (fun z => T z.1 * U z.2) := by
  obtain ⟨a,ha,b,hb⟩ := ht
  obtain ⟨d,hd,f,hf⟩ := hu
  refine ⟨min a d, lt_min ha hd, b+f, fun z => ?_⟩
  rw [map_mul]
  refine (mul_le_mul (hb z.1) (hf z.2) (apply_nonneg _ _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  change _ ≤ b + f - min a d * (C.size z.1 + E.size z.2)
  rw [mul_add, sub_add_sub_comm]
  exact sub_le_sub le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (C.nn _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (E.nn _)))

theorem Decay.products {m : ℕ} {T : Fin m → X → K}
    (h : ∀ j, C.Decay v (T j)) :
    (C.pow m).Decay v (fun x => ∏ j, T j (x j)) := by
  cases m with
  | zero =>
    refine ⟨1,zero_lt_one,0,fun x => ?_⟩
    simp [pow]
  | succ m =>
    obtain ⟨e,he,b,hb⟩ := Decay.uniform h
    refine ⟨e,he,∑ _ : Fin (m+1), b, fun x => ?_⟩
    rw [map_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg _ _) (fun j _ => hb j (x j))).trans ?_
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact le_rfl

theorem Decay.sums [Fintype I] (hv : IsNonarchimedean v) {T : I → X → K}
    (h : ∀ i, C.Decay v (T i)) : C.Decay v (fun x => ∑ i, T i x) := by
  cases isEmpty_or_nonempty I with
  | inl h0 =>
    refine ⟨1,zero_lt_one,0,fun x => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero]
    exact (Real.exp_pos _).le
  | inr h1 =>
    obtain ⟨e,he,b,hb⟩ := Decay.uniform h
    refine ⟨e,he,b,fun x => ?_⟩
    exact (hv.apply_sum_le_sup Finset.univ_nonempty).trans
      (Finset.sup'_le _ _ fun i _ => hb i x)

end Cuts

def single [Fintype D] (S : D → X → K) (V : D → Z → K) (x : X × Z) : K :=
  ∑ d, S d x.1 * V d x.2

def words [Fintype I] {m : ℕ} (w : I → Fin m → D) (S : D → X → K)
    (V : I → Z → K) (x : (Fin m → X) × Z) : K :=
  ∑ i, (∏ j, S (w i j) (x.1 j)) * V i x.2

theorem single_decay [Fintype D] {C : Cuts X} {G : Cuts Z}
    (hv : IsNonarchimedean v) {S : D → X → K} {V : D → Z → K}
    (hs : ∀ d, C.Decay v (S d)) (ht : ∀ d, G.Decay v (V d)) :
    (C.prod G).Decay v (single S V) :=
  Cuts.Decay.sums hv (T := fun d (x : X × Z) => S d x.1 * V d x.2) (fun d => (hs d).mul (ht d))

theorem words_decay [Fintype I] {m : ℕ} (w : I → Fin m → D) {C : Cuts X} {G : Cuts Z}
    (hv : IsNonarchimedean v) {S : D → X → K} {V : I → Z → K}
    (hs : ∀ d, C.Decay v (S d)) (ht : ∀ i, G.Decay v (V i)) :
    ((C.pow m).prod G).Decay v (words w S V) :=
  Cuts.Decay.sums hv (T := fun i (x : (Fin m → X) × Z) => (∏ j, S (w i j) (x.1 j)) * V i x.2)
    (fun i => (Cuts.Decay.products (T := fun j => S (w i j)) (fun j => hs (w i j))).mul (ht i))


end
end Erdos366.Prices.Body
