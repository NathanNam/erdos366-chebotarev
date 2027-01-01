import B3Axes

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
/-- The linear valuation lower bound, written with v = exp(-valuation). -/
def Decay (C : Cuts X) (v : AbsoluteValue K ℝ) (T : X → K) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∃ b : ℝ, ∀ x, v (T x) ≤ Real.exp (b - e * C.size x)

variable (C : Cuts X) (p : Price W v)

theorem soft_entries [Fintype I] (L : Layout Plane I) {s : Finset Plane}
    (hs : s.Nonempty) (hl : L.supp ⊆ s) (T : I → K) :
    p.val L T ≤ soft (W s) (fun i => logBot (v (T i))) := by
  let E (i : I) := T i • fun j => if j = i then (1 : K) else 0
  have hsum : T = ∑ i, E i := funext fun j => by simp [E]
  calc
    _ = p.val L (∑ i, E i) := congrArg (p.val L) hsum
    _ ≤ _ := (p.val_sum_le_soft hs hl E).trans (soft_mono (p.width_nonneg s hs)
      (fun i => by simp [E, p.val_smul, p.val_delta]))

theorem bounded_of_decay (hm : C.Mass) {T : X → K} (hd : C.Decay v T) :
    C.Bounded p T := by
  obtain ⟨e,he,b,hb⟩ := hd
  let s := insert (0 : Plane) C.sites
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  let w := W s
  have hw : 0 ≤ w := p.width_nonneg s hs
  have hu (n : ℕ) : C.slice p T n ≤
      soft w (fun i => (↑(b - e * C.size (C.inc n i)) : WithBot ℝ)) := by
    have hl : (C.lay n).supp ⊆ s := (C.contains n).trans (Finset.subset_insert _ _)
    refine (soft_entries p _ hs hl _).trans (soft_mono hw fun i => ?_)
    rw [← expBot_le_expBot, expBot_logBot (apply_nonneg _ _), expBot_coe]
    exact hb _
  rcases hw.eq_or_lt with h | h
  · refine ⟨b, fun n => (hu n).trans ?_⟩
    rw [← h, soft_zero]
    exact Finset.sup_le fun i _ => WithBot.coe_le_coe.mpr
      (sub_le_self b (mul_nonneg he.le (C.nn _)))
  obtain ⟨B,hB,hM⟩ := hm (w⁻¹ * e) (mul_pos (inv_pos.mpr h) he)
  refine ⟨b + w * Real.log B, fun n => (hu n).trans ?_⟩
  rw [← scaleBot_le_scaleBot (inv_pos.mpr h), ← expBot_le_expBot, expBot_soft h.ne',
    scaleBot_coe, expBot_coe, mul_add, inv_mul_cancel_left₀ h.ne', Real.exp_add,
    Real.exp_log hB]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM n) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [scaleBot_coe, expBot_coe, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end Cuts


end
end Erdos366.Prices.Body
