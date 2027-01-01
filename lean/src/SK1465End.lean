import SK1464End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (s : Spacing.Data k)

theorem pos1465 (h : 0 < k) (t : Spacing.Data k) : 0 < t.r := by
  let _ : NeZero k := ⟨h.ne'⟩
  exact sum_pos (fun i _ => sub_pos.mpr (t.width i)) univ_nonempty

theorem entropy1465 {D : Type} [Fintype D] (z : D → ℝ) (hp : ∀ i, 0 < z i)
    {r : ℝ} (hr : 0 < r) (hs : ∑ i, z i = r) (hM : 0 < M)
    (hc : Fintype.card D ≤ M) :
    r * log r - ∑ i, z i * log (z i) ≤ r * log M := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hu := div_pos hr hm
  have h (i : D) :
      z i * log r - z i * log (z i) ≤ z i * log M + (r/M-z i) := by
    have hl := log_le_sub_one_of_pos (div_pos hu (hp i))
    rw [log_div hu.ne' (hp i).ne',log_div hr.ne' hm.ne'] at hl
    have hw := mul_le_mul_of_nonneg_left hl (hp i).le
    rw [mul_sub (z i) (r/M/z i),mul_div_cancel₀ _ (hp i).ne'] at hw
    linarith only [hw]
  have he := sum_le_sum (s:=univ) fun i _ => h i
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,hs,sum_const,card_univ,nsmul_eq_mul] at he
  have hv := mul_le_mul_of_nonneg_right (show (Fintype.card D:ℝ) ≤ M by exact_mod_cast hc) hu.le
  rw [mul_div_cancel₀ _ hm.ne'] at hv
  linarith only [he,hv]

theorem joined1465 :
    (∑ j, interaction802 (slice1457 hk hM s j)) ≤
      interaction802 s + s.r/2 * log M := by
  have h := entropy1465 (fun j => (slice1457 hk hM s j).r)
    (fun j => pos1465 ((counts1456 hk hM le_rfl).1 j) _) (pos1465 hk s)
    (widths1457 hk hM s) hM (by rw [Fintype.card_fin]; exact min_le_left _ _)
  have h' := loss1464 hk hM s
  dsimp only at h'
  linarith only [h,h']


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pos1465
#print axioms Erdos366.Skeleton.Neutral.entropy1465
#print axioms Erdos366.Skeleton.Neutral.joined1465
