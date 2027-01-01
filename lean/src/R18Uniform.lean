import R18Stack

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 OAI.NumberTheory.Beal.Jets NumberField
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {k : ℕ}

theorem larger_gap {k : ℕ} {M N : ℝ} {t : ℕ → ℝ}
    (h : Gaps k N t) (hm : M ≤ N) : Gaps k M t :=
  fun i hi => hm.trans (h i hi)

/-- The new gap absorbs the lower bound deficit for all old columns,
the absolute size of the new weights and the unshifted cost divided by
the smallest frequency. No upper bound on the frequency is needed. -/
theorem extend_uniform (A : Stack p E k) (D : Part p E) (Z : D.block.I → Fin A.full.m → E)
    {l M : ℝ} (hl : 0 < l) (hp : Uniform A l M) :
    Uniform (insertBlock A D Z) l (M + ‖D.w‖ + |depthCost A.full D.block Z| / l) := by
  obtain ⟨hk,hM,hp⟩ := hp
  let L := depthCost A.full D.block Z
  let N := M + ‖D.w‖ + |L| / l
  have nd : 0 ≤ |L| / l := div_nonneg (abs_nonneg _) hl.le
  have ge : M ≤ N := by
    unfold N
    linarith only [nd,norm_nonneg D.w]
  refine ⟨Nat.succ_pos _,hM.trans ge,?_⟩
  intro t ht
  have last : N ≤ t (k-1) - t k := by
    simpa only [Nat.sub_add_cancel hk] using ht (k-1) (by omega)
  obtain ⟨hw,hs⟩ := hp t (fun i hi => ge.trans (ht i (by omega)))
  have hd (j) : |D.w j| ≤ ‖D.w‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm D.w j
  constructor
  · change ∀ i, t k - N ≤ Fin.append (A.shifts t) (fun j => t k + D.w j) i
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      linarith only [hw j,ge,hM,last]
    · rw [Fin.append_right]
      unfold N
      linarith only [nd,hM,neg_le_abs (D.w j),hd j]
  · intro u hu
    have hg (i j) : L + u * (t k + D.w j) ≤ u * A.shifts t i := by
      have ht' : |L|/l ≤ A.shifts t i - (t k + D.w j) := by
        unfold N at last
        linarith only [last,hw i,le_abs_self (D.w j),hd j]
      have h1 := mul_le_mul_of_nonneg_left ht' (hl.trans_le hu).le
      have h2 := mul_le_mul_of_nonneg_right hu nd
      have h3 : l * (|L| / l) = |L| := mul_div_cancel₀ _ hl.ne'
      linarith only [le_abs_self L,h1,h2,h3]
    change localValue (extend A.full D.block Z)
      (Fin.append (A.shifts t) (fun j => t k + D.w j)) u = _
    rw [split_at _ _ _ _ _ u hg,hs u hu,translate,snoc_sum]
    rfl

theorem uniform {A : Stack p E k} (ha : Built A) {l : ℝ} (hl : 0 < l) :
    ∃ M, Uniform A l M := by
  induction ha with
  | first D => exact ⟨_,start_uniform l D⟩
  | step A D Z _ ih =>
    obtain ⟨M,hM⟩ := ih
    exact ⟨_,extend_uniform A D Z hl hM⟩

end
end Erdos366.Split
