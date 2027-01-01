import L62Tilt
import L62Positive
import L62Sum

/-! Refinement by nontrivial cyclic factors over the actual tilt. -/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets SymStep

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- A finite filtration with successive quotients V₀/(z), viewed as A-modules
through reduction. The running total and upper bound use ord(p) = 1. -/
inductive Valued (p : Nat.Primes) (x : ℝ) :
    (M : Type) → [AddCommGroup M] → [Module (prism p).A M] → ℝ → Prop where
  | zero (M : Type) [AddCommGroup M] [Module (prism p).A M] [Subsingleton M] :
      Valued p x M 0
  | step {M N : Type} [AddCommGroup M] [Module (prism p).A M]
      [AddCommGroup N] [Module (prism p).A N]
      {c : ℝ} {z : Tilt p} (hz : z ≠ 0) (hpos : 0 < val0 p z) (hle : val0 p z ≤ x)
      (f : M →ₗ[(prism p).A] N) (g : N →ₗ[(prism p).A] Vcyc p z)
      (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
      (hg : Function.Surjective g) (h : Valued p x M c) :
      Valued p x N (c + val0 p z)

private theorem replace_ker {R N Q S : Type} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    [AddCommGroup S] [Module R S] (g : N →ₗ[R] Q) (e : Q ≃ₗ[R] S) :
    LinearMap.ker g = LinearMap.ker (e.toLinearMap.comp g) := by
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact ⟨fun h => by rw [h, map_zero], fun h => e.injective (h.trans (map_zero e).symm)⟩

theorem valued_of_positive (p : Nat.Primes) {M : Type} [AddCommGroup M]
    [Module (prism p).A M] {x r : ℝ} (h : Positive (prism p) x M r) :
    Valued p x M r := by
  induction h with
  | zero B => exact .zero B
  | step ht hn hpos hle f g hf hfg hg _ ih =>
    obtain ⟨z,hz,he,⟨e⟩⟩ := actual_factor p _ ht hn
    rw [← he] at hpos hle ⊢
    exact .step hz hpos hle f (e.toLinearMap.comp g) hf (hfg.trans (replace_ker g e))
      (e.surjective.comp hg) ih

theorem positive_of_valued (p : Nat.Primes) {M : Type} [AddCommGroup M]
    [Module (prism p).A M] {x r : ℝ} (h : Valued p x M r) :
    Positive (prism p) x M r := by
  induction h with
  | zero B => exact .zero B
  | step hz hpos hle f g hf hfg hg _ ih =>
    obtain ⟨t,ht,hn,he,⟨e⟩⟩ := factor_of_tilt p _ hz
    rw [he] at hpos hle ⊢
    exact .step ht hn hpos hle f (e.toLinearMap.comp g) hf (hfg.trans (replace_ker g e))
      (e.surjective.comp hg) ih

theorem refined_vcyc (p : Nat.Primes) (z : Tilt p) (hz : z ≠ 0) :
    Refined (prism p) (Vcyc p z) (val0 p z) := by
  obtain ⟨t,ht,hn,he,⟨e⟩⟩ := factor_of_tilt p z hz
  rw [he]
  exact refined_equiv (prism p) e.symm (refined_pair (prism p) ht hn)

/-- For an arbitrary finite decomposition, including the empty family. -/
theorem valuation_sum (p : Nat.Primes) {ι : Type} [Fintype ι] {M : Type}
    [AddCommGroup M] [Module (prism p).A M] (z : ι → Tilt p) (hz : ∀ i, z i ≠ 0)
    (e : M ≃ₗ[(prism p).A] (∀ i, Vcyc p (z i))) :
    length (prism p) M = ∑ i, val0 p (z i) := by
  apply Sized.eq_length (prism p)
  apply refined_sized (prism p)
  apply refined_equiv (prism p) e.symm
  exact sum_refined (prism p) (fun i => Vcyc p (z i)) (fun i => val0 p (z i))
    (fun i => refined_vcyc p _ (hz i))

/-- Convert the normalized valuation to the logarithmic units of Section 6. -/
theorem val0_units (p : Nat.Primes) (z : Tilt p) :
    val0 p z * Real.log p.val = -Real.log ‖(z.untilt : ℂ_[p])‖ :=
  ord_units p _

/-- The actual tilt is a valuation domain. Compare two brackets upstairs and
reduce the resulting divisibility witness to the constant coefficient. -/
instance tilt_valuation (p : Nat.Primes) : ValuationRing (Tilt p) where
  cond' a b := by
    have cmp (u v : Tilt p)
        (h : ‖(prism p).θ (bracket p v)‖ ≤ ‖(prism p).θ (bracket p u)‖) : u ∣ v := by
      have hd := (prism p).T_dvd (bracket_mem p u) (bracket_mem p v) h
      simpa only [reduction_bracket] using map_dvd (reduction p) hd
    rcases le_total ‖(prism p).θ (bracket p b)‖ ‖(prism p).θ (bracket p a)‖ with h|h
    · obtain ⟨c,hc⟩ := cmp a b h
      exact ⟨c,Or.inl hc.symm⟩
    · obtain ⟨c,hc⟩ := cmp b a h
      exact ⟨c,Or.inr hc.symm⟩

#print axioms valued_of_positive
#print axioms positive_of_valued
#print axioms refined_vcyc
#print axioms valuation_sum
#print axioms val0_units
#print axioms tilt_valuation

end
end Global366.Jet.L62
