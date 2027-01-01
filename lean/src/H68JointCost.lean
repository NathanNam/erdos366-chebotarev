import H68JointBase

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

/-- A fixed floor contributes the identical reading at all three tops. -/
theorem Joint.interp (h : Joint θ R₀ R₁ Rm) : Read.Interp θ R₀ R₁ Rm := by
  cases h with
  | fixed R => exact Read.interp_refl _ _
  | move hf P a x y z hz =>
    rw [Probe.read_sup hf,Probe.read_sup hf,Probe.read_sup hf]
    exact (Read.interp_read_shift hf P hz).sup (Read.interp_refl _ _)
  | tap f x y z hz => exact Read.interp_tap f hz

variable {β : Type*} {d : Finset β} {F₀ F₁ Fm : β → Read L A}

theorem joint_interp (B : Read L A)
    (h : ∀ k ∈ d, Joint θ (F₀ k) (F₁ k) (Fm k)) :
    Read.Interp θ (B ⊔ d.sup F₀) (B ⊔ d.sup F₁) (B ⊔ d.sup Fm) :=
  (Read.interp_refl θ B).sup (Read.interp_finset_sup fun k hk => (h k hk).interp)

/-- Joint cost for a finite family in one fixed context. Each movable
reading may use its own sector, target group, shift and argument. -/
theorem joint_cost (B : Read L A) (hθ : θ ∈ Icc 0 1)
    (h : ∀ k ∈ d, Joint θ (F₀ k) (F₁ k) (Fm k)) :
    (B ⊔ d.sup Fm).cost ≤
      (1-θ) • (B ⊔ d.sup F₀).cost + θ • (B ⊔ d.sup F₁).cost :=
  (joint_interp B h).cost hθ

/-- The cost above the fixed reading B satisfies the same inequality. -/
theorem joint_gain (B : Read L A) (hθ : θ ∈ Icc 0 1)
    (h : ∀ k ∈ d, Joint θ (F₀ k) (F₁ k) (Fm k)) :
    (B ⊔ d.sup Fm).cost - B.cost ≤
      (1-θ) • ((B ⊔ d.sup F₀).cost - B.cost) +
        θ • ((B ⊔ d.sup F₁).cost - B.cost) := by
  rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sub_add_cancel,one_smul]
  exact sub_le_sub (joint_cost B hθ h) le_rfl

end
end Erdos366.Raise
