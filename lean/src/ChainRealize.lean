import ChainBase

/-! The row change of a chain certificate yields the project's actual
graded subspaces and a factorization of each complex active minor.
The row pairing is arbitrary. -/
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

def activeEquiv (k : ℕ) : Active o k ≃ Active q k :=
  D.e.subtypeEquiv fun i => by rw [D.orders]

theorem lead_det : (D.C * M).det = 1 := by
  have hl : (D.C * M).IsLowerTriangular := by
    intro i j h
    have hij : i < j := h
    exact (D.lead i j hij.le).trans (ite_eq_right hij.ne)
  rw [Matrix.det_of_isLowerTriangular _ hl]
  exact prod_eq_one fun i _ => (D.lead i i le_rfl).trans (ite_eq_left rfl)

include D in
theorem free : LinearIndependent K M.row := by
  have hd := D.lead_det
  rw [Matrix.det_mul] at hd
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  intro h
  change M.det = 0 at h
  rw [h,mul_zero] at hd
  exact zero_ne_one hd

include D in
theorem free_at (k : ℕ) : LinearIndependent K (atLevel q M.row k) :=
  D.free.comp _ Subtype.val_injective

theorem at_row (k : ℕ) (i : Active o k) :
    (D.C * M).row i.val =
      ∑ j : Active q k, D.C i.val j.val • M.row j.val := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun j => k ≤ q j)
    (fun j => D.C i.val j • M.row j)
  have hz : (∑ j : {j // ¬k ≤ q j}, D.C i.val j.val • M.row j.val) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [D.support _ _ ((lt_of_not_ge j.property).trans_le i.property),zero_smul]
  rw [hz,add_zero] at he
  refine Eq.trans ?_ he.symm
  funext j
  simp only [Matrix.row,Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem level_eq (k : ℕ) :
    level K M.row q k = level K (D.C * M).row o k := by
  symm
  unfold level
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (D.C * M).row i.val ∈ _
    rw [D.at_row k i]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (subset_span ⟨j,rfl⟩)
  · have hi : LinearIndependent K (atLevel o (D.C * M).row k) :=
      (Matrix.linearIndependent_rows_of_det_ne_zero (D.lead_det ▸ one_ne_zero :
        (D.C * M).det ≠ 0)).comp _ Subtype.val_injective
    rw [finrank_span_eq_card (D.free_at k),finrank_span_eq_card hi,
      Fintype.card_congr (D.activeEquiv k)]

theorem leads {p : I → ℕ} (hp : StrictMono p) (k : ℕ) :
    Leads p (fun i : Active o k => p i.val)
      (atLevel o (D.C * M).row k)
      (atLevel o (1 : Matrix I I K).row k) := by
  constructor
  · intro i j hj
    have h : i.val < j := hp.lt_iff_lt.mp hj
    exact (D.lead i.val j h.le).trans (ite_eq_right h.ne)
  intro i
  funext j
  rw [piece_apply]
  change (if p j = p i.val then (D.C * M) i.val j else 0) =
    (1 : Matrix I I K) i.val j
  rw [Matrix.one_apply]
  by_cases h : i.val = j
  · subst j
    simp [D.lead i.val i.val le_rfl]
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (hp.injective h'.symm))]

include D in
theorem adapted {p : I → ℕ} (hp : StrictMono p) :
    Adapted p M.row q (1 : Matrix I I K).row o := by
  intro k _ t
  rw [D.level_eq k]
  let A := atLevel o (D.C * M).row k
  let W := span K {v | ∃ i, k ≤ o i ∧ p i = t ∧ (1 : Matrix I I K).row i = v}
  have hh := D.leads hp k
  have hi : LinearIndependent K (atLevel o (1 : Matrix I I K).row k) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero
      (show (1 : Matrix I I K).det ≠ 0 from by rw [Matrix.det_one]; exact one_ne_zero)).comp _
        Subtype.val_injective
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := earlier_span hh hi hx.1 hx.2
    have hl : span K {v | ∃ i : Active o k, p i.val < t+1 ∧ A i = v} ≤
        W.comap (piece K p t) := by
      apply span_le.mpr
      rintro _ ⟨i,hj,rfl⟩
      change piece K p t (A i) ∈ W
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with h|h
      · have e : piece K p t (A i) = (1 : Matrix I I K).row i.val := by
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

theorem cut_mul (k : ℕ) :
    cut D.C o k D.e * M.submatrix (fun i : Active o k => D.e i.val)
      (fun i : Active o k => i.val) =
      (D.C * M).submatrix (fun i : Active o k => i.val) (fun i : Active o k => i.val) := by
  ext i j
  have h := congrFun (D.at_row k i) j.val
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  refine Eq.trans ?_ h.symm
  rw [Matrix.mul_apply]
  exact Equiv.sum_comp (D.activeEquiv k)
    (fun t => D.C i.val t.val * M t.val j.val)

theorem built_matched (k : ℕ) :
    Built ((M.submatrix (fun i : Active o k => D.e i.val)
      (fun i : Active o k => i.val)).map σ) := by
  apply Built.cancel (D.built k)
  rw [← Matrix.map_mul,D.cut_mul]
  apply Built.lower
  · intro i j h
    have hij : i.val < j.val := h
    rw [Matrix.map_apply,Matrix.submatrix_apply,D.lead _ _ hij.le,ite_eq_right hij.ne,map_zero]
  · intro i
    rw [Matrix.map_apply,Matrix.submatrix_apply,D.lead _ _ le_rfl,ite_eq_left rfl,map_one,norm_one]

include D in
theorem built_minor (k : ℕ) (e : Active o k ≃ Active q k) :
    Built ((M.submatrix (fun i => (e i).val) (fun i : Active o k => i.val)).map σ) := by
  let r := (D.activeEquiv k).trans e.symm
  have h := (D.built_matched k).reorder r (Equiv.refl _)
  have he : ∀ i, D.e (r.symm i).val = (e i).val := by
    intro i
    exact congrArg Subtype.val ((D.activeEquiv k).apply_symm_apply (e i))
  convert h using 1
  ext i j
  simp [Matrix.reindex_apply,he]

end Cert
end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms Cert.free_at
#print axioms Cert.adapted
#print axioms Cert.built_matched
#print axioms Cert.built_minor
