import Q18Product

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {E J V : Type} [Field E] [Fintype J] [DecidableEq J] [AddCommGroup V] [Module E V]
variable (q : J → ℕ) (b c : J → V)

theorem level_replace (a : Moves E q b c) (i : J) (d : J → E)
    (hq : ∀ j, q j < q i → d j = 0)
    (he : ∀ j, j ≠ i → c j = b j) (hi : c i = ∑ j, d j • b j) (l : ℕ) :
    (change E q l b c).det = if l ≤ q i then d i else 1 := by
  have hc := change_spec q l b c (a.2.2 l)
  split_ifs with ht
  · let k : Active q l := ⟨i,ht⟩
    let r : Active q l → E := fun j => d j.val
    have e : Coeff q l b c ((1 : Matrix (Active q l) (Active q l) E).updateRow k r) := by
      intro z
      by_cases hz : z = k
      · subst z
        rw [Matrix.updateRow_self]
        change ∑ j : Active q l, d j.val • b j.val = c i
        rw [hi, ← Fintype.sum_subtype_add_sum_subtype (fun j => l ≤ q j) (fun j => d j • b j)]
        have hn : (∑ j : {j // ¬ l ≤ q j}, d j.val • b j.val) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [hq _ (lt_of_lt_of_le (not_le.mp j.property) ht),zero_smul]
        rw [hn,add_zero]
      · rw [Matrix.updateRow_ne hz,he _ (fun h => hz (Subtype.ext h))]
        exact coeff_id (E:=E) q l b z
    rw [coeff_unique q l b c a.1 hc e,det_replace]
  · have e : Coeff q l b c (1 : Matrix (Active q l) (Active q l) E) := by
      intro z
      have hn : z.val ≠ i := fun h => ht (h ▸ z.property)
      rw [he _ hn]
      exact coeff_id q l b z
    rw [coeff_unique q l b c a.1 hc e,Matrix.det_one]

theorem multDet_replace (a : Moves E q b c) (i : J) (d : J → E)
    (hq : ∀ j, q j < q i → d j = 0)
    (he : ∀ j, j ≠ i → c j = b j) (hi : c i = ∑ j, d j • b j) :
    multDet E q b c = d i ^ q i := by
  unfold multDet
  simp_rw [level_replace q b c a i d hq he hi]
  rw [levels_count, min_eq_right (Finset.le_sup (f:=q) (Finset.mem_univ i))]

end
end Erdos366.Flag
