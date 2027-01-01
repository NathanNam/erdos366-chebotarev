import H68JointCost

namespace Erdos366.Raise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : ι → Type} {A : ∀ i, Env (X i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {I : Sector} {θ : ℝ} {R₀ R₁ Rm : Read L A}

variable {β : Type*} {d : Finset β} {F₀ F₁ Fm : β → Read L A}

theorem mix_secant {a t : ℝ} (s : ℝ) (ht : a < t) :
    mix ((s-a)/(t-a)) a t = s := by
  unfold mix
  have h := (sub_pos.mpr ht).ne'
  field_simp
  ring

/-- The secant inequality at actual joint costs, including any fixed
reading B. The cost at the floor need not vanish. -/
theorem joint_secant (B : Read L A) {a s t : ℝ}
    (ha : a ≤ s) (hs : s ≤ t) (ht : a < t)
    (h : ∀ k ∈ d, Joint ((s-a)/(t-a)) (F₀ k) (F₁ k) (Fm k)) :
    (t-a) • ((B ⊔ d.sup Fm).cost - (B ⊔ d.sup F₀).cost) ≤
      (s-a) • ((B ⊔ d.sup F₁).cost - (B ⊔ d.sup F₀).cost) := by
  have hp := sub_pos.mpr ht
  have hθ : (s-a)/(t-a) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha) hp.le, (div_le_one hp).mpr (sub_le_sub hs le_rfl)⟩
  have hc := joint_cost B hθ h
  rw [sub_smul,one_smul,sub_add_eq_add_sub,add_sub_assoc,← smul_sub] at hc
  have h' := smul_le_smul_of_nonneg_left (sub_le_iff_le_add'.mpr hc) hp.le
  rwa [smul_smul,mul_div_cancel₀ _ hp.ne'] at h'

/-- Lines 7474–7479. If a smaller top attains the proposed linear cost
and that expression bounds the endpoint from above, equality propagates.
The two inputs are comparisons of actual reading costs. -/
theorem joint_saturation (B : Read L A) (S : Asymptotic u) {a s t : ℝ}
    (ha : a < s) (hs : s ≤ t)
    (h : ∀ k ∈ d, Joint ((s-a)/(t-a)) (F₀ k) (F₁ k) (Fm k))
    (hl : (s-a) • S ≤ (B ⊔ d.sup Fm).cost - (B ⊔ d.sup F₀).cost)
    (hu : (B ⊔ d.sup F₁).cost - (B ⊔ d.sup F₀).cost ≤ (t-a) • S) :
    (B ⊔ d.sup F₁).cost - (B ⊔ d.sup F₀).cost = (t-a) • S := by
  have ht := ha.trans_le hs
  have hw := (smul_le_smul_of_nonneg_left hl (sub_nonneg.mpr ht.le)).trans
    (joint_secant B ha.le hs ht h)
  rw [smul_comm (t-a) (s-a)] at hw
  exact hu.eq_or_lt.resolve_right fun h' =>
    (smul_lt_smul_of_pos_left h' (sub_pos.mpr ha)).not_ge hw

end
end Erdos366.Raise
