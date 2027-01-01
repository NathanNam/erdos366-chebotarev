import V19Target
import V19Def
import U18ScalarBasis
import L62Presentation

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} (τ : ι → Layer.Slot p E) (q : ι → ℕ)

/-- The refinement supplies finite presentation over the Witt ring. -/
theorem target_presented [Fintype ι] (x : Tilt p) (hx : x ≠ 0) :
    let _ := Module.compHom (targetQuot τ q x) (algebraMap (prism p).A ((prism p).R E))
    Module.FinitePresentation (prism p).A (targetQuot τ q x) := by
  let _ := Module.compHom (targetQuot τ q x) (algebraMap (prism p).A ((prism p).R E))
  exact fp_refined (prism p) (N := targetQuot τ q x) (target_refined τ q x hx)

section
variable {S M N : Type} [CommRing S] [Algebra (prism p).A S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

/-- At zero energy, even with dependent rows, the target vanishes
after the cutoff. This is uniform in the chosen nonzero representative. -/
theorem cut_zero (x : Tilt p) (hx : x ≠ 0) (h0 : nu p x = 0) (W : Submodule S N)
    (hW : LinearMap.range (cutoff p S x • (LinearMap.id : N →ₗ[S] N)) ≤ W) :
    Subsingleton (N ⧸ W) := by
  have hd : cutoff p S x ∣ (1:S) := by
    have h := map_dvd (algebraMap (prism p).A S) (cutoff_dvd p hx one_ne_zero
      (show nu p x ≤ nu p 1 by rw [h0,identity_zero]))
    rw [bracket_identity,map_one] at h
    exact h
  obtain ⟨t,ht⟩ := hd
  have hz (y : N ⧸ W) : y = 0 := by
    obtain ⟨y,rfl⟩ := W.mkQ_surjective y
    refine (Submodule.Quotient.mk_eq_zero W).mpr (hW ⟨t • y,?_⟩)
    change cutoff p S x • t • y = y
    rw [← mul_smul,← ht,one_smul]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem factor_zero (L : M →ₗ[S] N) (P : ℕ) (x : Tilt p) (hx : x ≠ 0)
    (h0 : nu p x = 0) : Subsingleton (factorQuot L P (cutoff p S x)) :=
  cut_zero x hx h0 _ le_sup_right

end

theorem target_zero (x : Tilt p) (hx : x ≠ 0) (h0 : nu p x = 0) :
    Subsingleton (targetQuot τ q x) := cut_zero x hx h0 _ le_rfl

theorem finiteCost_zero {m : ℕ} (P : ℕ) (a : ι → Fin m → (prism p).R E)
    (F : Coordinates p E m) (u : Fin m → Tilt p)
    (x : Tilt p) (hx : x ≠ 0) (h0 : nu p x = 0) :
    finiteCost τ q P a F u x = 0 := by
  let := factor_zero (requests (parameter τ) (corrected a F u) q) P x hx h0
  unfold finiteCost
  rw [(rrefined_sized _ _ (trivial_refinement (prism p)
    (algebraMap (prism p).A ((prism p).R E))
    (factorQuot (requests (parameter τ) (corrected a F u) q) P
      (cutoff p ((prism p).R E) x)))).eq_length,zero_mul]

end
end Erdos366.FiniteImage
