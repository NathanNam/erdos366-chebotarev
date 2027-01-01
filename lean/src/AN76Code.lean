import AN76Conditional

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
open Finset

def alphabet (r : ℕ) : Finset ℤ :=
  {0,(modulus r:ℤ),-(modulus r:ℤ)}

def length (S : ℝ) (z : ℤ) : ℝ :=
  Real.exp (-S) + (S + Real.log 2) * (if z ≠ 0 then 1 else 0)

theorem kraft_one (S : ℝ) (r : ℕ) :
    ∑ z ∈ alphabet r, Real.exp (-length S z) ≤ 1 := by
  have hp : 0 < (modulus r:ℤ) := by unfold modulus; omega
  have hn : -(modulus r:ℤ) ≠ 0 := by omega
  have ht : (modulus r:ℤ) ≠ -(modulus r:ℤ) := by omega
  have h0 : (0:ℤ) ∉ ({(modulus r:ℤ),-(modulus r:ℤ)} : Finset ℤ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have h1 : (modulus r:ℤ) ∉ ({-(modulus r:ℤ)} : Finset ℤ) := by
    simpa only [mem_singleton] using ht
  rw [alphabet,sum_insert h0,sum_insert h1,sum_singleton]
  let u := Real.exp (-S)
  have ha : Real.exp (-(u + (S + Real.log 2))) = (Real.exp u)⁻¹ * u / 2 := by
    rw [neg_add,neg_add,Real.exp_add,Real.exp_add,Real.exp_neg u,Real.exp_neg (Real.log 2),
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
    dsimp [u]
    ring
  simp only [length,ne_eq,not_true_eq_false,ite_false,hp.ne',hn,not_false_eq_true,ite_true,
    mul_one,mul_zero,add_zero]
  change Real.exp (-u) + (Real.exp (-(u + (S + Real.log 2))) +
    Real.exp (-(u + (S + Real.log 2)))) ≤ 1
  rw [ha,Real.exp_neg]
  calc
    _ = (u + 1) / Real.exp u := by ring
    _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr (Real.add_one_le_exp _)

variable {ι X : Type} [Fintype ι]
def code (S : ℝ) (z : ι → ℤ) : ℝ := ∑ i, length S (z i)

variable [DecidableEq ι]
theorem kraft (S : ℝ) (r : ℕ) (x : X → ι → ℤ) (h : ∀ a i, (x a i).natAbs ≤ r)
    (s : Finset (ι → ℤ)) (hs : (s : Set (ι → ℤ)) ⊆ Set.range (vector r x)) :
    ∑ w ∈ s, Real.exp (-code S w) ≤ 1 := by
  have hl : s ⊆ Fintype.piFinset (fun _ : ι => alphabet r) := by
    intro w hw
    obtain ⟨a,rfl⟩ := hs hw
    apply Fintype.mem_piFinset.mpr
    intro i
    simpa only [vector,alphabet,mem_insert,mem_singleton] using
      support (x a.1 i) (h a.1 i) (a.2.1 i)
  refine (sum_le_sum_of_subset_of_nonneg hl
    (fun w _ _ => (Real.exp_pos (-code S w)).le)).trans ?_
  simp only [code,← sum_neg_distrib,Real.exp_sum]
  rw [sum_prod_piFinset (alphabet r) (fun (_ : ι) z => Real.exp (-length S z))]
  exact prod_le_one₀ (fun _ _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (fun _ _ => kraft_one S r)

end
end Erdos366.Carry
