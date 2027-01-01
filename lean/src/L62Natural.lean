import L62Factors

/-! The valuation and length in the natural logarithm units of Section 6.
As in the source, only nonzero denominators occur in the cyclic factors. -/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def nu (p : Nat.Primes) (z : Tilt p) : ℝ := -Real.log ‖(z.untilt : ℂ_[p])‖

def lam (p : Nat.Primes) (M : Type) [AddCommGroup M] [Module (prism p).A M] : ℝ :=
  length (prism p) M * Real.log p.val

theorem nu_eq (p : Nat.Primes) (z : Tilt p) : nu p z = val0 p z * Real.log p.val :=
  (val0_units p z).symm

/-- A filtration by V₀/(z) with the source bound 0 < ν♭(z) ≤ x. -/
inductive NaturalSeries (p : Nat.Primes) (x : ℝ) :
    (M : Type) → [AddCommGroup M] → [Module (prism p).A M] → ℝ → Prop where
  | zero (M : Type) [AddCommGroup M] [Module (prism p).A M] [Subsingleton M] :
      NaturalSeries p x M 0
  | step {M N : Type} [AddCommGroup M] [Module (prism p).A M]
      [AddCommGroup N] [Module (prism p).A N]
      {c : ℝ} {z : Tilt p} (hz : z ≠ 0) (hpos : 0 < nu p z) (hle : nu p z ≤ x)
      (f : M →ₗ[(prism p).A] N) (g : N →ₗ[(prism p).A] Vcyc p z)
      (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
      (hg : Function.Surjective g) (h : NaturalSeries p x M c) :
      NaturalSeries p x N (c + nu p z)

theorem natural_of_valued (p : Nat.Primes) {M : Type} [AddCommGroup M]
    [Module (prism p).A M] {x r : ℝ} (h : Valued p x M r) :
    NaturalSeries p (x * Real.log p.val) M (r * Real.log p.val) := by
  have hp := Real.log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.prop.one_lt)
  induction h with
  | zero B =>
    rw [zero_mul]
    exact .zero B
  | step hz hpos hle f g hf hfg hg _ ih =>
    rw [add_mul, ← nu_eq]
    exact .step hz (by rw [nu_eq]; exact mul_pos hpos hp)
      (by rw [nu_eq]; exact mul_le_mul_of_nonneg_right hle hp.le) f g hf hfg hg ih

theorem natural_unique (p : Nat.Primes) {M : Type} [AddCommGroup M]
    [Module (prism p).A M] {x r : ℝ} (h : NaturalSeries p x M r) : lam p M = r := by
  have h' : ∃ q : ℝ, Refined (prism p) M q ∧ q * Real.log p.val = r := by
    induction h with
    | zero B => exact ⟨0, .zero B, zero_mul _⟩
    | step hz _ _ f g hf hfg hg _ ih =>
      obtain ⟨q,hq,he⟩ := ih
      refine ⟨_, refined_exact (prism p) f g hf hfg hg hq (refined_vcyc p _ hz), ?_⟩
      rw [add_mul, he, nu_eq]
  obtain ⟨q,hq,he⟩ := h'
  rw [lam, Sized.eq_length (prism p) (refined_sized (prism p) hq), he]

theorem natural_sum (p : Nat.Primes) {ι : Type} [Fintype ι] {M : Type}
    [AddCommGroup M] [Module (prism p).A M] (z : ι → Tilt p) (hz : ∀ i, z i ≠ 0)
    (e : M ≃ₗ[(prism p).A] (∀ i, Vcyc p (z i))) :
    lam p M = ∑ i, nu p (z i) := by
  rw [lam, valuation_sum p z hz e, Finset.sum_mul]
  simp only [nu_eq]

#print axioms nu_eq
#print axioms natural_of_valued
#print axioms natural_unique
#print axioms natural_sum

end
end Global366.Jet.L62
