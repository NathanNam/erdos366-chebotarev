import V19Exact
import V19Def

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

open Erdos366.Flag
variable {S M N : Type} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N]

def multiples (N : Type) [AddCommGroup N] [Module S N] (z : S) :=
  LinearMap.range (z • (LinearMap.id : N →ₗ[S] N))

def slice (L : M →ₗ[S] N) (P : ℕ) (z : S) :=
  (multiples N z).mkQ.comp ((P:S) • L)

theorem slice_range (L : M →ₗ[S] N) (P : ℕ) (z : S) :
    LinearMap.range (slice L P z) = (factorImage L P z).map (multiples N z).mkQ := by
  have h : (multiples N z).map (multiples N z).mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  change _ = (LinearMap.range ((P:S) • L) ⊔ multiples N z).map _
  rw [Submodule.map_sup,h,sup_bot_eq,slice,LinearMap.range_comp]

/-- Retaining all occurrences, including coincident or zero rows, changes
the size of the target. It does not require independence to split its length. -/
theorem image_subtraction {p : Nat.Primes} [Algebra (prism p).A S]
    [Module.Finite (prism p).A S] [Module.Finite S M]
    (L : M →ₗ[S] N) (P : ℕ) (z : S) {r : ℝ}
    (h : RRefined (prism p) (algebraMap (prism p).A S) (N ⧸ multiples N z) r) :
    (∃ c, RRefined (prism p) (algebraMap (prism p).A S)
      (LinearMap.range (slice L P z)) c) ∧
    (∃ d, RRefined (prism p) (algebraMap (prism p).A S) (factorQuot L P z) d) ∧
    aLength p S (LinearMap.range (slice L P z)) + aLength p S (factorQuot L P z) =
      aLength p S (N ⧸ multiples N z) := by
  obtain ⟨c,d,hc,hd,he⟩ := cut_parts h _ (range_fg (slice L P z))
  rw [slice_range] at hd
  have hh := lift_series (Submodule.quotientQuotientEquivQuotient
    (multiples N z) (factorImage L P z) le_sup_right) hd
  exact ⟨⟨c,hc⟩,⟨d,hh⟩,by rw [series_value hc,series_value hh,series_value h,he,add_mul]⟩

end
end Erdos366.FiniteImage
