import L62Length
import L62Residue
import L62DFlag

noncomputable section
namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable (p : Nat.Primes) (z : Tilt p) (L : ℕ)

abbrev Trunc := D p (bracket p z) L

/-- Every finite presentation over D, with scalars restricted by the quotient map. -/
def ModuleClaim (M : Type) [AddCommGroup M] [Module (Trunc p z L) M] : Prop :=
  let _ := Module.compHom M (algebraMap (prism p).A (Trunc p z L))
  Nonempty (Flag (prism p) M) ∧
  (∀ σ : Flag (prism p) M, charge p σ = lam p M ∧
    Flag.Each (prism p) (fun P _ _ => NaturalSeries p (nu p z) P (lam p P)) σ) ∧
  (∀ σ τ : Flag (prism p) M, charge p σ = charge p τ) ∧
  (Nontrivial M → 0 < lam p M) ∧
  NaturalSeries p (nu p z) M (lam p M) ∧
  (∃ w : Tilt p, w ≠ 0 ∧ nu p w = lam p M) ∧
  (∀ w : Tilt p, w ≠ 0 → nu p w = lam p M → ∀ m : M, bracket p w • m = 0)

theorem module_claim (hz : z ≠ 0) (M : Type) [AddCommGroup M] [Module (Trunc p z L) M]
    [Module.FinitePresentation (Trunc p z L) M] : ModuleClaim p z L M := by
  let _ := Module.compHom M (algebraMap (prism p).A (Trunc p z L))
  have : IsScalarTower (prism p).A (Trunc p z L) M :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h := fp_modules (prism p)
    (cut_refined p (bracket p z) (bracket_mem p z) (bracket_ne_zero p hz) L) (M := M)
  have hzI (a : (prism p).A) (ha : a ∈ cutIdeal p (bracket p z) L) (m : M) : a • m = 0 := by
    change Ideal.Quotient.mk (cutIdeal p (bracket p z) L) a • m = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
  have hkill := hzI (bracket p z) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hp := hzI ((p.val : (prism p).A)^L) (Ideal.subset_span (Set.mem_insert _ _))
  refine ⟨flag_exists _ (power_series _ h L hp), fun σ => along p hz σ hkill, ?_, ?_,
    series_of_refined p hz h hkill, annihilator p h⟩
  · intro σ τ
    exact (along p hz σ hkill).1.trans (along p hz τ hkill).1.symm
  · intro hne
    exact mul_pos (refined_length_pos _ h) (log_pos p)

def dlength (M : Type) [AddCommGroup M] [Module (Trunc p z L) M] : ℝ :=
  let _ := Module.compHom M (algebraMap (prism p).A (Trunc p z L))
  lam p M

theorem drefined (hz : z ≠ 0) (M : Type) [AddCommGroup M] [Module (Trunc p z L) M]
    [Module.FinitePresentation (Trunc p z L) M] :
    RRefined (prism p) (algebraMap (prism p).A (Trunc p z L)) M
      (let _ := Module.compHom M (algebraMap (prism p).A (Trunc p z L))
       length (prism p) M) := by
  let _ := Module.compHom M (algebraMap (prism p).A (Trunc p z L))
  have : IsScalarTower (prism p).A (Trunc p z L) M :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact fp_modules (prism p) (cut_refined p (bracket p z)
    (bracket_mem p z) (bracket_ne_zero p hz) L) (M := M)

end Global366.Jet.L62
