import SK1552End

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


theorem fine1771 (I : Sector) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : Finset Sector, I.Partition p ∧ ∀ J ∈ p, J.hi - J.lo ≤ δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((I.hi - I.lo) / δ)
  have hm' := (div_lt_iff₀ hδ).mp hm
  clear hm
  induction m generalizing I with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hm'
    exact False.elim (hm'.not_ge (sub_nonneg.mpr I.lt.le))
  | succ m ih =>
    by_cases h : I.hi - I.lo ≤ δ
    · exact ⟨{I}, I.partition_singleton, by simpa using h⟩
    let A : Sector := ⟨I.lo, I.lo + δ, by linarith⟩
    let B : Sector := ⟨I.lo + δ, I.hi, by linarith⟩
    have sp : I.Split A B := ⟨rfl, rfl, rfl⟩
    have hB : B.hi - B.lo < (m:ℝ) * δ := by
      change I.hi - (I.lo + δ) < _
      rw [Nat.cast_succ, add_mul, one_mul] at hm'
      linarith
    obtain ⟨p,hp,w⟩ := ih B hB
    refine ⟨insert A p, sp.bisect.insert hp, ?_⟩
    intro J hJ
    rcases Finset.mem_insert.mp hJ with rfl | hj
    · change I.lo + δ - I.lo ≤ δ
      linarith
    · exact w J hj

theorem rectangles1771 (I : Sector) (P : Plane) (ε : ℝ) (hε : 0 < ε) :
    ∃ (p : Finset Sector) (h : Sector → ℝ), I.Partition p ∧
      (∀ J, 0 < h J) ∧ (∀ J ∈ p, ∀ s ∈ J, max 0 (temp s P) ≤ h J) ∧
      ∑ J ∈ p, h J * J.mass ≤ (I.w {0,P} - I.dot 0) + ε := by
  let δ : ℝ := (ε / 2) / (|P 0| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp,w⟩ := fine1771 I δ hδ
  let h : Sector → ℝ := fun J => max 0 (temp J.lo P) + ε / 2
  have hpos (J : Sector) : 0 < h J :=
    add_pos_of_nonneg_of_pos (le_max_left ..) (half_pos hε)
  have osc (J : Sector) (hJ : J ∈ p) (s : ℝ) (hs : s ∈ J) :
      |temp s P - temp J.lo P| ≤ ε / 2 := by
    rw [show temp s P - temp J.lo P = P 0 * (s - J.lo) by unfold temp; ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    calc
      _ ≤ |P 0| * δ := mul_le_mul_of_nonneg_left
        ((sub_le_sub_right hs.2 J.lo).trans (w J hJ)) (abs_nonneg _)
      _ ≤ (|P 0| + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨p, h, hp, hpos, ?_, ?_⟩
  · intro J hJ s hs
    apply max_le (hpos J).le
    unfold h
    linarith [(abs_le.mp (osc J hJ s hs)).2, le_max_right (0:ℝ) (temp J.lo P)]
  have price (J : Sector) (hJ : J ∈ p) : h J * J.mass ≤ J.w {0,P} + ε * J.mass := by
    have small : J.width (fun _ => h J - ε) ≤ J.w {0,P} := by
      apply Sector.width_mono (f := fun _ => h J - ε) (g := topTemp {0,P}) _ continuous_const
        (continuous_topTemp _)
      intro s hs
      rw [topTemp_pair, temp_zero]
      unfold h
      rw [sub_le_iff_le_add, ← le_sub_iff_add_le]
      apply max_le
      · linarith [le_max_left (0:ℝ) (temp s P)]
      · linarith [(abs_le.mp (osc J hJ s hs)).1, le_max_right (0:ℝ) (temp s P)]
    rw [J.width_const] at small
    linarith
  calc
    _ ≤ ∑ J ∈ p, (J.w {0,P} + ε * J.mass) := Finset.sum_le_sum price
    _ = I.w {0,P} + ε * I.mass := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hp.mass, ← hp.w]
    _ ≤ (I.w {0,P} - I.dot 0) + ε := by
      rw [I.dot_zero, sub_zero]
      exact add_le_add_right (mul_le_of_le_one_right hε.le I.mass_le_one) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fine1771
#print axioms Erdos366.Skeleton.Neutral.rectangles1771
