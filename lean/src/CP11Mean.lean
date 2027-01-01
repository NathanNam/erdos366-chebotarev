import OAI.NumberTheory.Beal.WindowPrice.Factors
import OAI.NumberTheory.Beal.Mean.Solve
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos366.ReturnGate
noncomputable section
set_option autoImplicit false
open scoped Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice

/-- Uniformly almost nonnegative on some finite template and every dilate. -/
def ConeTests : Set (Factor → ℝ) :=
  {f | Mean.Bdd f ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (w : J → Factor),
      ∀ x : Factor, 0 ≤ ∑ j, (f (x * w j) + ε)}

theorem templates_add {f g : Factor → ℝ} (hf : f ∈ ConeTests) (hg : g ∈ ConeTests) :
    f + g ∈ ConeTests := by
  refine ⟨hf.1.add hg.1,fun ε he => ?_⟩
  obtain ⟨I,fi,ni,u,hu⟩ := hf.2 (ε/2) (half_pos he)
  obtain ⟨J,fj,nj,v,hv⟩ := hg.2 (ε/2) (half_pos he)
  refine ⟨I × J,inferInstance,inferInstance,fun t => u t.1 * v t.2,fun x => ?_⟩
  rw [Fintype.sum_prod_type]
  have a := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hu (x * v j))
  have b := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hv (x * u i))
  rw [Finset.sum_comm] at a
  refine (add_nonneg a b).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply,mul_assoc,mul_comm (v j) (u i)]
  ring

theorem template_diff (s : Factor) {f : Factor → ℝ} (hf : Mean.Bdd f) :
    (fun x => f (x * s) - f x) ∈ ConeTests := by
  refine ⟨(hf.comp (· * s)).sub hf,fun ε he => ?_⟩
  obtain ⟨c,hc⟩ := hf
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (2*c/ε))
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hp' : 0 < n := by exact_mod_cast hp
  have bound := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  let _ : NeZero n := ⟨hp'.ne'⟩
  refine ⟨Fin n,inferInstance,inferInstance,fun i => s^i.val,fun x => ?_⟩
  have eq : ∀ k : ℕ, f (x * s^k * s) - f (x * s^k) =
      f (x * s^(k+1)) - f (x * s^k) := fun k => by rw [pow_succ,mul_assoc]
  rw [← Finset.sum_range (fun i => f (x * s^i * s) - f (x * s^i) + ε),
      Finset.sum_add_distrib]
  simp only [eq,Finset.sum_range_sub (fun i => f (x*s^i)),Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,pow_zero,mul_one]
  linarith [(abs_le.mp (hc (x*s^n))).1,(abs_le.mp (hc x)).2]

theorem invariant_exists :
    ∃ m : Mean Factor, ∀ (s : Factor) (f : Factor → ℝ), Mean.Bdd f →
      m (fun x => f (x * s)) = m f := by
  have z : (0 : Factor → ℝ) ∈ ConeTests := by
    refine ⟨Mean.Bdd.const 0,fun ε he => ⟨Unit,inferInstance,inferInstance,fun _ => 1,?_⟩⟩
    exact fun _ => Finset.sum_nonneg fun _ _ => add_nonneg le_rfl he.le
  have feas : ∀ f ∈ ConeTests, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε := by
    intro f hf ε he
    obtain ⟨J,_,_,w,hw⟩ := hf.2 ε he
    by_contra! fail
    exact (hw 1).not_gt (Finset.sum_neg (fun j _ => fail _) Finset.univ_nonempty)
  obtain ⟨m,h⟩ := Mean.solve ConeTests z
    (fun f hf g hg => ⟨_,templates_add hf hg,fun _ => le_rfl⟩) feas (fun _ hf => hf.1)
  refine ⟨m,fun s f hf => ?_⟩
  have l := h _ (template_diff s hf)
  have r := h _ (template_diff s hf.neg)
  rw [Mean.sub] at l r
  change 0 ≤ m (-(fun x => f (x * s))) - m (-f) at r
  rw [map_neg,map_neg] at r
  linarith

def dilation : Mean Factor := invariant_exists.choose

theorem dilation_invariant (s : Factor) (f : Factor → ℝ) (hf : Mean.Bdd f) :
    dilation (fun x => f (x * s)) = dilation f :=
  invariant_exists.choose_spec s f hf


end
end Erdos366.ReturnGate
