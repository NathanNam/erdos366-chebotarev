import Y69Factor

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter

open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets
variable {q : Nat.Primes}

variable {S : Type} [AddCommGroup S] [Module (prism q).A S]
variable {N : Type} [AddCommGroup N] [Module (prism q).A N]
variable {M : Type} [AddCommGroup M] [Module (prism q).A M]
variable {P : Type*} [Preorder P]
variable (cost : P → ℝ) (kills : P → Submodule (prism q).A S)
variable (π : S →ₗ[(prism q).A] N) (base : P) (x R : ℝ)

/-- Run the filtration on any submodule embedded in the quotient.
The lower bound on the final cost is not required. -/
theorem lift_chain (hs : Function.Surjective π) (ha : Antitone kills)
    (h0 : LinearMap.ker π ≤ kills base)
    (step : ∀ P' ≤ base, ∀ w : S, ∀ z : Tilt q, z ≠ 0 → nu q z ≤ x →
      (q.val:(prism q).A) • w ∈ kills P' → bracket q z • w ∈ kills P' →
      ∃ Q ≤ P', w ∈ kills Q ∧ cost P' - cost Q ≤ nu q z * R)
    {c : ℝ} (hf : NaturalSeries q x M c) (i : M →ₗ[(prism q).A] N) :
    ∃ Q ≤ base, (∀ w, π w ∈ LinearMap.range i → w ∈ kills Q) ∧
      cost base - cost Q ≤ c * R := by
  induction hf with
  | zero T =>
    refine ⟨base,le_rfl,?_,by simp⟩
    rintro w ⟨a,ha'⟩
    apply h0
    rw [LinearMap.mem_ker,← ha',Subsingleton.elim a 0,map_zero]
  | @step A B _ _ _ _ r z hz _ hy f g _ he hg _ ih =>
    obtain ⟨Q,hQ,hk,hc⟩ := ih (i.comp f)
    obtain ⟨b,hb⟩ := hg 1
    obtain ⟨w,hw⟩ := hs (i b)
    have prev (v : S) (t : B) (hv : π v = i t) (ht : g t = 0) : v ∈ kills Q := by
      have hmem : t ∈ LinearMap.range f := he.symm ▸ (LinearMap.mem_ker.mpr ht)
      obtain ⟨m,rfl⟩ := hmem
      exact hk v ⟨m,hv.symm⟩
    have scale (a : (prism q).A) (ha' : a • (1 : Vcyc q z) = 0) : a • w ∈ kills Q := by
      apply prev _ (a • b)
      · rw [map_smul,hw,map_smul]
      · rw [map_smul,hb,ha']
    obtain ⟨T,hT,ht,hc'⟩ := step Q hQ w z hz hy (scale _ (factor_p z)) (scale _ (factor_z z))
    refine ⟨T,hT.trans hQ,?_,by rw [add_mul]; linarith⟩
    rintro v ⟨t,hv⟩
    obtain ⟨a,ha'⟩ := factor_span (g t)
    have hp : v - a • w ∈ kills Q := by
      apply prev _ (t - a • b)
      · rw [map_sub,map_smul,hw,← hv,map_sub,map_smul]
      · rw [map_sub,map_smul,hb,ha',sub_self]
    simpa only [sub_add_cancel] using (kills T).add_mem (ha hT hp) ((kills T).smul_mem a ht)

theorem quotient_bound (hs : Function.Surjective π) (ha : Antitone kills)
    (h0 : LinearMap.ker π ≤ kills base)
    (step : ∀ P' ≤ base, ∀ w : S, ∀ z : Tilt q, z ≠ 0 → nu q z ≤ x →
      (q.val:(prism q).A) • w ∈ kills P' → bracket q z • w ∈ kills P' →
      ∃ Q ≤ P', w ∈ kills Q ∧ cost P' - cost Q ≤ nu q z * R)
    (finish : ∀ P', (∀ w, w ∈ kills P') → cost P' = 0)
    {c : ℝ} (hf : NaturalSeries q x N c) : cost base ≤ c * R := by
  obtain ⟨Q,_,h,hc⟩ := lift_chain cost kills π base x R hs ha h0 step hf LinearMap.id
  rwa [finish Q (fun w => h w ⟨_,rfl⟩),sub_zero] at hc

end
end Erdos366.Cyclic
