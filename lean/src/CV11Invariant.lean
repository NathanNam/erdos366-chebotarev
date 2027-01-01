import OAI.NumberTheory.Beal.WindowPrice.Candidate
import OAI.NumberTheory.Beal.Mean.Solve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

namespace Erdos366.PacketCosts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open scoped Classical

/-- Multiplicative invariance for every bounded function of the positive factor. -/
def Invariant (M : Mean Factor) : Prop :=
  ∀ (w : Factor) (f : Factor → ℝ), Mean.Bdd f → M (fun g => f (g*w)) = M f

/-- A finite multiset may depend on the required accuracy. Every translate
must have average at least minus that accuracy. -/
def lowerTests : Set (Factor → ℝ) :=
  {f | Mean.Bdd f ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : I → Factor),
      ∀ g : Factor, 0 ≤ ∑ i, (f (g * u i) + ε)}

theorem plus_lower {f h : Factor → ℝ} (hf : f ∈ lowerTests) (hh : h ∈ lowerTests) :
    f + h ∈ lowerTests := by
  refine ⟨hf.1.add hh.1,?_⟩
  intro ε he
  obtain ⟨I,_,_,u,hu⟩ := hf.2 (ε/2) (half_pos he)
  obtain ⟨J,_,_,v,hv⟩ := hh.2 (ε/2) (half_pos he)
  refine ⟨I × J,inferInstance,inferInstance,fun p => u p.1 * v p.2,fun g => ?_⟩
  have eq : ∀ x, (f + h) x + ε = (f x + ε/2) + (h x + ε/2) :=
    fun x => by rw [Pi.add_apply]; ring
  simp only [eq]
  rw [Finset.sum_add_distrib]
  apply add_nonneg
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_nonneg fun j _ => ?_
    simpa only [mul_comm _ (v j), ← mul_assoc] using hu (g * v j)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun i _ => ?_
    simpa only [mul_assoc] using hv (g * u i)

theorem translated (w : Factor) (f : Factor → ℝ) (hf : Mean.Bdd f) :
    (fun g => f (g*w) - f g) ∈ lowerTests := by
  refine ⟨(hf.comp (fun g => g*w)).sub hf,?_⟩
  intro ε he
  obtain ⟨c,hc⟩ := hf
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2*c/ε) 0)
  have hn' := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  have hp : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hn)
  refine ⟨Fin n,inferInstance,Fin.pos_iff_nonempty.mp hp,fun i => w^i.val,fun g => ?_⟩
  have ht : ∑ i : Fin n, (f (g*w^i.val*w) - f (g*w^i.val)) =
      f (g*w^n) - f g := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f (g*w^i*w)-f (g*w^i)) n]
    simpa only [pow_succ,← mul_assoc,pow_zero,mul_one] using
      (Finset.sum_range_sub (fun i => f (g*w^i)) n)
  rw [Finset.sum_add_distrib,ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [(abs_le.mp (hc (g*w^n))).1,(abs_le.mp (hc g)).2,hn']

theorem choose_mean : ∃ M : Mean Factor, Invariant M := by
  have hz : (0 : Factor → ℝ) ∈ lowerTests :=
    ⟨Mean.Bdd.const 0,fun ε he => ⟨Unit,inferInstance,inferInstance,fun _ => 1,
      fun _ => by simpa using he.le⟩⟩
  have weak : ∀ f ∈ lowerTests, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε := by
    intro f hf ε he
    obtain ⟨I,_,_,u,hu⟩ := hf.2 ε he
    by_contra! bad
    exact (hu 1).not_gt (Finset.sum_neg (fun i _ => bad (1*u i)) Finset.univ_nonempty)
  obtain ⟨M,h⟩ := Mean.solve lowerTests hz
    (fun _ hf _ hh => ⟨_,plus_lower hf hh,fun _ => le_rfl⟩) weak (fun _ hf => hf.1)
  refine ⟨M,fun w f hf => ?_⟩
  have a := h _ (translated w f hf)
  have b := h _ (translated w (-f) hf.neg)
  simp only [Pi.neg_apply,Mean.sub,Mean.neg] at a b
  linarith

def dilation : Mean Factor := choose_mean.choose

theorem invariant : Invariant dilation := choose_mean.choose_spec

/-- The invariant mean satisfies the precise weighted test needed by the
library's packed grid. Cancel the common positive factor before averaging. -/
theorem dilation_le {f : Factor → ℝ} {c : ℝ} (hf : Mean.Bdd f)
    {J : Type} [Fintype J] [Nonempty J] (w : J → Factor)
    (h : ∀ g : Factor, ∑ j, (g * w j).val * f (g * w j) ≤
      (∑ j, (g * w j).val) * c) : dilation f ≤ c := by
  let r := fun j (g : Factor) => (w j).val * f (g * w j)
  have hh : ∀ g : Factor, ∑ j, r j g ≤ (∑ j, (w j).val)*c := by
    intro g
    apply le_of_mul_le_mul_left _ g.property
    rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
    have hval (x y : Factor) : (x*y).val = x.val*y.val := rfl
    simpa only [r,hval,mul_assoc] using h g
  have hb := Mean.Bdd.sum Finset.univ r
    (fun j _ => (hf.comp (fun g => g*w j)).smul (w j).val)
  have a := dilation.le_const hb hh
  rw [Mean.sum] at a
  have e : ∀ j, dilation (r j) = (w j).val * dilation f :=
    fun j => by dsimp only [r]; rw [Mean.mul,invariant (w j) f hf]
  simp only [e,← Finset.sum_mul] at a
  exact le_of_mul_le_mul_left a
    (Finset.sum_pos (fun j _ => (w j).property) Finset.univ_nonempty)

end
end Erdos366.PacketCosts
