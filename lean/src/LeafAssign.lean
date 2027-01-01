import OrthoFinal
import FlagFinite

/-! An arbitrary family of orders on a common finite mesh can be
encoded by prefixes of one equal-share dyadic tree. The count of
leaves is bounded by twice the maximum of one and the peak order.
This assignment by itself gives no bound on dispersion. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000

variable {K P : Type} [Field K] [NumberField K] [Fintype P]
  (D : Mesh) (q : P → Profile (Aut K))

def meshPeak : ℕ :=
  univ.sup (fun i : P => univ.sup (fun g : Aut K => (range D.N).sup (fun m => q i g (D.z m))))

theorem peak_bound (h : ∀ i, D.Step (q i)) (h0 : ∀ i g u, u ≤ 0 → q i g u = 0)
    (i : P) (g : Aut K) (u : ℝ) : q i g u ≤ meshPeak D q := by
  by_cases hu : 0 < u
  · by_cases hc : u ∈ Set.Ico (D.z 0) (D.z D.N)
    · obtain ⟨m,hm,ht⟩ := mesh_cell D hc
      rw [(h i).on_cell g m hm u ht]
      unfold meshPeak
      apply le_trans _ (Finset.le_sup (f:=fun i : P => univ.sup (fun g : Aut K => (range D.N).sup (fun m => q i g (D.z m)))) (mem_univ i))
      apply le_trans _ (Finset.le_sup (f:=fun g : Aut K => (range D.N).sup (fun m => q i g (D.z m))) (mem_univ g))
      exact Finset.le_sup (f:=fun m => q i g (D.z m)) (mem_range.mpr hm)
    · rw [(h i).off_grid g u hu hc]
      exact Nat.zero_le _
  · rw [h0 i g u (le_of_not_gt hu)]
    exact Nat.zero_le _

def prefixDepth (m : ℕ) := Nat.log 2 (max 1 (m-1)) + 1

theorem prefix_size (m : ℕ) :
    2 ≤ 2^prefixDepth m ∧ m ≤ 2^prefixDepth m ∧ 2^prefixDepth m ≤ 2 * max 1 m := by
  have hn : max 1 (m-1) ≠ 0 := by omega
  have a := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (max 1 (m-1))
  have b := Nat.pow_log_le_self 2 hn
  unfold prefixDepth
  refine ⟨by omega,by omega,?_⟩
  rw [pow_succ]
  omega

omit [Fintype P] in
def prefixMarks (m : ℕ) : Marks K P (Fin m) := fun i l g u => l.val < q i g u

omit [Fintype P] in
theorem prefix_step (m : ℕ) (h : ∀ i, D.Step (q i)) (i : P) (l : Fin m) :
    D.Step (indicator (prefixMarks q m) i l) := by
  refine ⟨D.positive,D.increasing,?_,?_⟩
  · intro g j hj t ht
    have he : prefixMarks q m i l g t ↔ prefixMarks q m i l g (D.z j) := by
      unfold prefixMarks
      rw [(h i).on_cell g j hj t ht]
    unfold indicator
    by_cases ht : prefixMarks q m i l g t
    · rw [ite_eq_left ht,ite_eq_left (he.mp ht)]
    · rw [ite_eq_right ht,ite_eq_right (mt he.mpr ht)]
  · intro g t ht hz
    simp [indicator,prefixMarks,(h i).off_grid g t ht hz]

omit [Fintype P] in
theorem prefix_counts {m : ℕ} (hm : ∀ i g u, q i g u ≤ m) :
    counts (prefixMarks q m) = q := by
  funext i g u
  apply Eq.trans _ (Diagonal.marked_count (hm i g u))
  unfold counts
  apply sum_congr rfl
  intro l _
  by_cases hl : l.val < q i g u <;> simp [indicator,prefixMarks,hl]

theorem leaf_assignment (h : ∀ i, D.Step (q i)) (h0 : ∀ i g u, u ≤ 0 → q i g u = 0) :
    ∃ (L : Type) (_ : Fintype L) (depth : L → ℕ) (a : Marks K P L),
      2 ≤ Fintype.card L ∧ (∀ l, 0 < depth l) ∧ (∑ l, ((2:ℝ)^depth l)⁻¹) = 1 ∧
      counts a = q ∧ ∀ i l, D.Step (indicator a i l) := by
  let d := prefixDepth (meshPeak D q)
  obtain ⟨h₂,hm,_⟩ := prefix_size (meshPeak D q)
  refine ⟨Fin (2^d),inferInstance,fun _ => d,prefixMarks q (2^d),?_,fun _ => Nat.succ_pos _,
    ?_,prefix_counts q (fun i g u => (peak_bound D q h h0 i g u).trans hm),prefix_step D q _ h⟩
  · rw [Fintype.card_fin]
    exact h₂
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_inv_cancel₀ (by positivity)]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms peak_bound
#print axioms prefix_size
#print axioms prefix_step
#print axioms prefix_counts
#print axioms leaf_assignment
