import SK183Margin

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)



theorem pigeon224 {δ M C r : ℝ} (hδ : 0 < δ) (hr : r < M)
    (f : ℕ → ℝ)
    (h : ∀ᶠ L : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      M*((L:ℝ)*δ-C) ≤ δ * ∑ k ∈ Finset.range L, f (j+k)) :
    ∃ gap : ℕ, ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧ r ≤ f t := by
  have hd := mul_pos hδ (sub_pos.mpr hr)
  obtain ⟨L,hw,hL⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (M*C/(δ*(M-r)))))).exists
  have he := (div_lt_iff₀ hd).mp hL
  refine ⟨L,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0] with j hj hj0
  by_contra hno
  have hu : (∑ k ∈ Finset.range L, f (j+k)) ≤ ∑ _k ∈ Finset.range L, r := by
    refine Finset.sum_le_sum fun k hk => le_of_not_ge fun hk' => ?_
    exact hno ⟨j+k,⟨Nat.le_add_right _ _,Nat.add_le_add_left (Finset.mem_range.mp hk).le _⟩,
      hj0.trans_le (Nat.le_add_right ..),hk'⟩
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hu
  linarith only [he, hj.trans (mul_le_mul_of_nonneg_left hu hδ.le)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pigeon224
