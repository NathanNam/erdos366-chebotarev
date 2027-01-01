import SK149Delta

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/-- The last line of Spectral 8.6, with no strict margin in the
stability inequality. H can absorb the constant term and the multiple
of projective height. -/
theorem run183 {ι : Type} {ρ ε C : ℝ} (hρ : 1 < ρ) (hε : 0 < ε)
    (ok : ℕ → Prop) (line : ℕ → ι) (H : ι → ℝ)
    (bad : ∀ᶠ j : ℕ in atTop, ¬ok j →
      (H (line j) ≤ C * ρ^j) ∧ (ρ^j * (ε/4) < H (line j)) ∧
        (¬ok (j+1) → line j = line (j+1))) :
    ∃ gap : ℕ, ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧ ok t := by
  obtain ⟨gap,hg⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
    (eventually_gt_atTop (C / (ε/4)))).exists
  have hgap := (div_lt_iff₀ (show 0 < ε/4 by linarith)).mp hg
  obtain ⟨j₀,hbad⟩ := eventually_atTop.1 bad
  refine ⟨gap,?_⟩
  filter_upwards [eventually_ge_atTop j₀,eventually_gt_atTop 0] with j hj hj₀
  by_contra h
  have hno (k : ℕ) (hk : k ≤ gap) : ¬ok (j+k) :=
    fun hgood => h ⟨j+k,⟨Nat.le_add_right _ _,Nat.add_le_add_left hk _⟩,
      lt_of_lt_of_le hj₀ (Nat.le_add_right ..),hgood⟩
  have hconst (k : ℕ) (hk : k ≤ gap) : line j = line (j+k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hl := Nat.le_of_succ_le hk
      exact (ih hl).trans ((hbad (j+k) (hj.trans (Nat.le_add_right ..))
        (hno k hl)).2.2 (hno (k+1) hk))
  have h₁ := (hbad j hj (hno 0 (Nat.zero_le _))).1
  have h₂ := (hbad (j+gap) (hj.trans (Nat.le_add_right ..)) (hno gap le_rfl)).2.1
  rw [← hconst gap le_rfl,pow_add,mul_assoc] at h₂
  have hp := pow_pos (zero_lt_one.trans hρ) j
  exact (mul_lt_mul_of_pos_left hgap hp).not_ge
    (h₂.le.trans (h₁.trans_eq (mul_comm _ _)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.run183
