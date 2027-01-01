import Q18Defs

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {E J V : Type} [Field E] [Fintype J] [DecidableEq J] [AddCommGroup V] [Module E V]

abbrev Active (q : J → ℕ) (l : ℕ) := {j // l ≤ q j}

def Coeff (q : J → ℕ) (l : ℕ) (b c : J → V)
    (M : Matrix (Active q l) (Active q l) E) : Prop :=
  ∀ i : Active q l, ∑ j : Active q l, M i j • b j.val = c i.val

variable (q : J → ℕ) (l : ℕ) (b c w : J → V)

omit [DecidableEq J] in
theorem has_coeff (hl : level E q l b = level E q l c) :
    ∃ M : Matrix (Active q l) (Active q l) E, Coeff q l b c M := by
  have sub (i : Active q l) : c i.val ∈ level E q l b := by
    rw [hl]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose d hd using fun i => (Submodule.mem_span_range_iff_exists_fun E).mp (sub i)
  exact ⟨Matrix.of d,hd⟩

omit [DecidableEq J] in
theorem coeff_unique (hb : LinearIndependent E b)
    {M N : Matrix (Active q l) (Active q l) E}
    (hm : Coeff q l b c M) (hn : Coeff q l b c N) : M = N := by
  have h : LinearIndependent E (fun j : Active q l => b j.val) :=
    hb.comp Subtype.val Subtype.val_injective
  ext i j
  exact Fintype.linearIndependent_iffₛ.mp h (M i) (N i) ((hm i).trans (hn i).symm) j

theorem coeff_id : Coeff q l b b (1 : Matrix (Active q l) (Active q l) E) := by
  intro i
  simp [Matrix.one_apply, ite_smul]

omit [DecidableEq J] in
theorem coeff_comp {M N : Matrix (Active q l) (Active q l) E}
    (hm : Coeff q l b c M) (hn : Coeff q l c w N) : Coeff q l b w (N * M) := by
  intro i
  simp only [Matrix.mul_apply,Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (hn i)
  exact Finset.sum_congr rfl fun j _ => (Finset.smul_sum ..).symm.trans (congrArg (fun v => N i j • v) (hm j))

variable (E) in
def change (q : J → ℕ) (l : ℕ) (b c : J → V) :
    Matrix (Active q l) (Active q l) E := by
  classical
  exact if hl : level E q l b = level E q l c then (has_coeff q l b c hl).choose else 0

omit [DecidableEq J] in
theorem change_spec (hl : level E q l b = level E q l c) :
    Coeff q l b c (change E q l b c) := by
  rw [change,dite_eq_left hl]
  exact (has_coeff q l b c hl).choose_spec

theorem change_id (h : LinearIndependent E b) :
    change E q l b b = 1 :=
  coeff_unique q l b b h (change_spec q l b b rfl) (coeff_id q l b)

omit [DecidableEq J] in
theorem change_comp (a : Moves E q b c) (z : Moves E q c w) :
    change E q l b w = change E q l c w * change E q l b c :=
  coeff_unique q l b w a.1 (change_spec q l b w ((a.2.2 l).trans (z.2.2 l)))
    (coeff_comp q l b c w (change_spec q l b c (a.2.2 l)) (change_spec q l c w (z.2.2 l)))

end
end Erdos366.Flag
