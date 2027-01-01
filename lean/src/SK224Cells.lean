import SK224Clip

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


open Erdos366.Skeleton.ShortRows

/-- A fixed prime strictly inside the run contributes the clipped
cell mass, even when its label differs from those of nearby primes. -/
theorem cell224 (D : Mesh) {m : ℕ} (hm : m < D.N) {ρ : ℝ} (hr : 1 < ρ)
    (j L : ℕ) (p : Nat.Primes) (hp : ρ^j / D.z 0 < p.val)
    (hq : (p.val:ℝ) ≤ ρ^(j+L)/D.z D.N) :
    1/(ρ * D.z m) - ρ/D.z (m+1) ≤
      (1-1/ρ)*∑ k ∈ Finset.range L, (if ShortRows.resonant D (ρ^(j+k)) ρ p m
        then (p.val:ℝ)/ρ^(j+k) else 0) := by
  have hρ := zero_lt_one.trans hr
  have h0 := D.positive
  have hN := bandPos183 D le_rfl
  have hx := bandPos183 D hm.le
  have hy := bandPos183 D hm
  let a := 1/(ρ*D.z m)
  let b := ρ/D.z (m+1)
  let Z := fun k : ℕ => (p.val:ℝ) / ρ^(j+k)
  let F := fun k : ℕ => -clip224 a b (Z k)
  have ha : a ≤ Z 0 := by
    have hl : D.z 0 ≤ ρ * D.z m :=
      (D.increasing.monotoneOn (Nat.zero_le _) hm.le (Nat.zero_le m)).trans
        (le_mul_of_one_le_left hx.le hr.le)
    refine (div_le_div_of_nonneg_left one_pos.le h0 hl).trans ?_
    dsimp only [Z, Nat.add_zero]
    rw [div_le_div_iff₀ h0 (pow_pos hρ j), one_mul]
    exact ((div_lt_iff₀ h0).mp hp).le
  have hb : Z L ≤ b := by
    have hu : D.z (m+1) ≤ D.z D.N := D.increasing.monotoneOn hm (le_refl D.N) hm
    refine le_trans (b := 1 / D.z D.N) ?_ ?_
    · dsimp only [Z]
      rw [div_le_div_iff₀ (pow_pos hρ _) hN, one_mul]
      exact (le_div_iff₀ hN).mp hq
    exact (div_le_div_of_nonneg_left one_pos.le hy hu).trans
      (div_le_div_of_nonneg_right hr.le hy.le)
  have hfl : -b ≤ F L := by
    dsimp only [F,clip224]
    rw [max_eq_left hb]
    exact neg_le_neg (min_le_right _ _)
  have hf0 : F 0 = -a := by
    dsimp only [F,clip224]
    rw [min_eq_left (ha.trans (le_max_right _ _))]
  refine le_trans (b := F L - F 0) ?_ ?_
  · change a - b ≤ _
    rw [hf0]
    linarith only [hfl]
  rw [← Finset.sum_range_sub F,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  dsimp only [F,Z]
  rw [neg_sub_neg,Nat.add_succ,pow_succ,← div_div]
  exact clipBand224 D hm hr (pow_pos hρ _) p

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cell224
