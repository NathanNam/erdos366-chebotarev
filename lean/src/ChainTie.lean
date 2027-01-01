import ChainRealize

/-! A priority may tie several coordinates of a chain. The rows on
a tied block can be replaced by an arbitrary common basis of that
block if the lifted matrix is the identity within the block. -/
namespace Global366.SlotEnergy.Component.Chain
open Matrix Submodule Finset Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
  {M : Matrix I I K} {q o : I → ℕ} {σ : K →+* ℂ}

namespace Cert
variable (D : Cert M q o σ)

include D in
theorem block_free {H : Matrix I I K} (hne : H.det ≠ 0) (k : ℕ) :
    LinearIndependent K (atLevel q (M * H).row k) := by
  have hd : M.det ≠ 0 := by
    have he := D.lead_det
    rw [Matrix.det_mul] at he
    intro hz
    rw [hz,mul_zero] at he
    exact zero_ne_one he
  have hm : (M * H).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hne
  exact (Matrix.linearIndependent_rows_of_det_ne_zero hm).comp _ Subtype.val_injective

theorem block_level {H : Matrix I I K} (hne : H.det ≠ 0) (k : ℕ) :
    level K (M * H).row q k = level K (D.C * (M * H)).row o k := by
  symm
  unfold level
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he := Fintype.sum_subtype_add_sum_subtype (fun j => k ≤ q j)
      (fun j => D.C i.val j • (M * H).row j)
    have hz : (∑ j : {j // ¬k ≤ q j}, D.C i.val j.val • (M * H).row j.val) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [D.support _ _ ((lt_of_not_ge j.property).trans_le i.property),zero_smul]
    rw [hz,add_zero] at he
    have hr : (D.C * (M * H)).row i.val =
        ∑ j : Active q k, D.C i.val j.val • (M * H).row j.val := by
      refine Eq.trans ?_ he.symm
      funext j
      simp only [Matrix.row,Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (D.C * (M * H)).row i.val ∈ _
    rw [hr]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (subset_span ⟨j,rfl⟩)
  · have hd : (D.C * (M * H)).det ≠ 0 := by
      rw [← Matrix.mul_assoc,Matrix.det_mul,D.lead_det,one_mul]
      exact hne
    have hi : LinearIndependent K (atLevel o (D.C * (M * H)).row k) :=
      (Matrix.linearIndependent_rows_of_det_ne_zero hd).comp _ Subtype.val_injective
    rw [finrank_span_eq_card (D.block_free hne k),finrank_span_eq_card hi,
      Fintype.card_congr (D.activeEquiv k)]

/-- The only new vanishing test under a monotone order concerns
strictly lower entries inside each group of equal priorities. -/
theorem priority_lead {p : I → ℕ} (hp : Monotone p)
    (ht : ∀ i j, j < i → p i = p j → (D.C * M) i j = 0) :
    ∀ i j, p i ≤ p j → (D.C * M) i j = if i = j then 1 else 0 := by
  intro i j h
  rcases le_or_gt i j with he | he
  · exact D.lead i j he
  · rw [ht i j he (le_antisymm h (hp he.le)),ite_eq_right he.ne']

variable {p : I → ℕ} {H : Matrix I I K}

theorem block_row (ht : ∀ i j, p i ≤ p j → (D.C * M) i j = if i = j then 1 else 0)
    (hb : ∀ i j, p i ≠ p j → H i j = 0) (i j : I) (h : p i ≤ p j) :
    (D.C * (M * H)) i j = H i j := by
  rw [← Matrix.mul_assoc,Matrix.mul_apply]
  have he : ∀ r, (D.C * M) i r * H r j = (if i = r then (1 : K) else 0) * H r j := by
    intro r
    by_cases hr : p r = p j
    · rw [ht i r (h.trans_eq hr.symm)]
    · rw [hb r j hr,mul_zero,mul_zero]
  simp only [he,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem block_leads (ht : ∀ i j, p i ≤ p j → (D.C * M) i j = if i = j then 1 else 0)
    (hb : ∀ i j, p i ≠ p j → H i j = 0) (k : ℕ) :
    Leads p (fun i : Active o k => p i.val)
      (atLevel o (D.C * (M * H)).row k) (atLevel o H.row k) := by
  constructor
  · intro i j hj
    have h : p i.val < p j := hj
    exact (D.block_row ht hb i.val j h.le).trans (hb i.val j h.ne)
  intro i
  funext j
  rw [piece_apply]
  change (if p j = p i.val then (D.C * (M * H)) i.val j else 0) = H i.val j
  split
  · next he => exact D.block_row ht hb i.val j he.symm.le
  · next he => exact (hb i.val j (Ne.symm he)).symm

theorem adapted_block (ht : ∀ i j, p i ≤ p j → (D.C * M) i j = if i = j then 1 else 0)
    (hb : ∀ i j, p i ≠ p j → H i j = 0) (hne : H.det ≠ 0) :
    Adapted p (M * H).row q H.row o := by
  intro k _ t
  rw [D.block_level hne k]
  let A := atLevel o (D.C * (M * H)).row k
  let W := span K {v | ∃ i, k ≤ o i ∧ p i = t ∧ H.row i = v}
  have hh := D.block_leads ht hb k
  have hi : LinearIndependent K (atLevel o H.row k) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hne).comp _ Subtype.val_injective
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := earlier_span hh hi hx.1 hx.2
    have hl : span K {v | ∃ i : Active o k, p i.val < t+1 ∧ A i = v} ≤
        W.comap (piece K p t) := by
      apply span_le.mpr
      rintro _ ⟨i,hj,rfl⟩
      change piece K p t (A i) ∈ W
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with h|h
      · have e : piece K p t (A i) = H.row i.val := by
          rw [← h]
          exact hh.head i
        rw [e]
        exact subset_span ⟨i.val,i.property,h,rfl⟩
      · have hz : piece K p t (A i) = 0 := piece_zero (hh.support i) h
        rw [hz]
        exact W.zero_mem
    exact hl hx'
  · apply span_le.mpr
    rintro _ ⟨i,hi',rfl,rfl⟩
    let j : Active o k := ⟨i,hi'⟩
    exact ⟨A j,⟨subset_span ⟨j,rfl⟩, hh.support j⟩,hh.head j⟩

theorem adapted_tied (hp : Monotone p)
    (ht : ∀ i j, j < i → p i = p j → (D.C * M) i j = 0) :
    Adapted p M.row q (1 : Matrix I I K).row o := by
  have hb : ∀ i j, p i ≠ p j → (1 : Matrix I I K) i j = 0 := by
    intro i j h
    rw [Matrix.one_apply,ite_eq_right (ne_of_apply_ne p h)]
  simpa only [Matrix.mul_one] using
    D.adapted_block (D.priority_lead hp ht) hb (by rw [Matrix.det_one]; exact one_ne_zero)

include D in
theorem built_read {R : Matrix I I K} (hr : H * R = 1) (k : ℕ)
    (e : Active o k ≃ Active q k) :
    Built ((((M * H) * R).submatrix (fun i => (e i).val)
      (fun i : Active o k => i.val)).map σ) := by
  rw [Matrix.mul_assoc,hr,Matrix.mul_one]
  exact D.built_minor k e

end Cert
end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms Cert.block_free
#print axioms Cert.adapted_block
#print axioms Cert.adapted_tied
#print axioms Cert.built_read
