import SK264End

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


open scoped BigOperators

omit [IsGalois ℚ E] in
/-- Word floors and the clipping radius keep all three evaluation
points in the allowed depth range. No distributional estimate is
needed for these deterministic bounds. -/
theorem range265 {C I J : Type} [Fintype C] [Nonempty C] [Fintype I] [Fintype J]
    (r : Readings E C G) {H : ℝ} (hH : 0 < H) (hi : Fintype.card I ≤ G)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Fin r.A ≃ (I → J))
    (hd : ∀ z, r.floor z = (G:ℝ)^6 + ∑ i, a i (word z i))
    (hg : 2 ≤ G) (hb : H*(G:ℝ) + radius203 G H ≤ (G:ℝ)^6/2) :
    let B := (G:ℝ)^6/2
    let μ := fun u => 𝔼 i, depth245 r u i
    let b := radius203 G H
    (∀ α, r.floor α + B ≤ (G:ℝ)^250) ∧ μ 0 + b ≤ (G:ℝ)^250 ∧
    (∀ u ∈ ({-B,B} : Set ℝ), μ u - b ∈ Set.Icc 0 ((G:ℝ)^250)) ∧
    μ 0 + b ∈ Set.Icc 0 ((G:ℝ)^250) := by
  intro B μ b
  have hg2 : 2 ≤ (G:ℝ) := by exact_mod_cast hg
  have hg1 : 1 ≤ (G:ℝ) := one_le_two.trans hg2
  have hlog := Real.log_nonneg hg1
  have hb0 : 0 ≤ b := by unfold b radius203; positivity
  have hB : B = (G:ℝ)^6/2 := rfl
  have hB0 : 0 ≤ B := by unfold B; positivity
  change H*(G:ℝ) + b ≤ B at hb
  have hbB := (le_add_of_nonneg_left (show 0 ≤ H*(G:ℝ) by positivity)).trans hb
  have hlarge : 2*(G:ℝ)^6 ≤ (G:ℝ)^250 := calc
    _ ≤ (G:ℝ)*(G:ℝ)^6 := mul_le_mul_of_nonneg_right hg2 (by positivity)
    _ = (G:ℝ)^7 := (pow_succ' (G:ℝ) 6).symm
    _ ≤ _ := pow_le_pow_right₀ hg1 (by decide : 7 ≤ 250)
  have floors (z : Fin r.A) :
      (G:ℝ)^6 ≤ r.floor z ∧ r.floor z ≤ (G:ℝ)^6 + H*(G:ℝ) := by
    rw [hd]
    refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (ha i _).1),
      add_le_add_right ?_ _⟩
    calc
      _ ≤ ∑ _i : I, H := Finset.sum_le_sum fun i _ => (ha i _).2
      _ = H * (Fintype.card I : ℝ) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hH.le
  have top (z : Fin r.A) : r.floor z + B ≤ (G:ℝ)^250 := by
    linarith only [(floors z).2,hb,hb0,hB,hlarge]
  have : Nonempty (Fin r.A) := ⟨⟨0,r.many⟩⟩
  have means (u : ℝ) :
      (G:ℝ)^6 + u ≤ μ u ∧ μ u ≤ (G:ℝ)^250 - B + u := by
    refine ⟨Finset.le_expect Finset.univ_nonempty fun i _ => ?_,
      Finset.expect_le Finset.univ_nonempty fun i _ => ?_⟩
    · exact add_le_add_left (floors i.1).1 u
    · exact add_le_add_left (le_sub_iff_add_le.mpr (top i.1)) u
  have cen : μ 0 + b ∈ Set.Icc 0 ((G:ℝ)^250) := by
    constructor
    · linarith only [(means 0).1,hB0,hB,hb0]
    · linarith only [(means 0).2,hbB]
  refine ⟨top,cen.2,?_,cen⟩
  intro u hu
  have hu' : -B ≤ u ∧ u ≤ B := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> simp [neg_le_self hB0]
  constructor
  · linarith only [(means u).1,hu'.1,hB,hbB]
  · linarith only [(means u).2,hu'.2,hb0]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.range265
