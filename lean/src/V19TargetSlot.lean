import P18Source
import L63End

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type}

/-- The target of the original requests after imposing a common top.
Rows are indexed by occurrence, including dependent repetitions. -/
abbrev targetQuot (τ : ι → Layer.Slot p E) (q : ι → ℕ) (x : Tilt p) :=
  Target (parameter τ) q ⧸ LinearMap.range
    (cutoff p ((prism p).R E) x • (LinearMap.id :
    Target (parameter τ) q →ₗ[(prism p).R E] Target (parameter τ) q))

section
variable {S : Type} [CommRing S]

abbrev cutSlot (z ξ : S) (j : ℕ) := S ⧸ Ideal.span ({z,ξ^j} : Set S)

theorem cutSlot_zero (z ξ : S) : Subsingleton (cutSlot z ξ 0) := by
  have ht : Ideal.span ({z,ξ^0} : Set S) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span (by simp)
  unfold cutSlot
  rw [ht]
  infer_instance

theorem trivial_refinement (F : Fontaine p) (φ : F.A →+* S)
    (M : Type) [AddCommGroup M] [Module S M] [Subsingleton M] : RRefined F φ M 0 := by
  let _ := Module.compHom M φ
  exact Refined.zero M

end

variable (t : Layer.Slot p E) (j : ℕ) (x : Tilt p)

/-- The precision estimate of 6.3, in its form before conversion from
a refined filtration to the numerical length. No positive lower bound
on the energy is necessary. -/
theorem slot_refined (hx : x ≠ 0) :
    RRefined (prism p) (algebraMap (prism p).A ((prism p).R E))
      (cutSlot (cutoff p ((prism p).R E) x) (slotXi (prism p) t.1 t.2) j)
      ((j:ℝ) * ord p ((prism p).θ (bracket p x))) := by
  by_cases hj : j = 0
  · subst j
    let := cutSlot_zero (cutoff p ((prism p).R E) x) (slotXi (prism p) t.1 t.2)
    rw [Nat.cast_zero,zero_mul]
    exact trivial_refinement _ _ _
  let := slot_free (prism p) E
  obtain ⟨n,hn⟩ := exists_nat_gt ((p.val:ℝ)^t.1 * ord p ((prism p).θ (bracket p x)))
  obtain ⟨η,he⟩ := top_multiplier (prism p) (algebraMap (prism p).A ((prism p).R E)) t.1
    (slotEv (prism p) t.1 t.2) (slotXi (prism p) t.1 t.2)
    (slotEv_incl (prism p) t.1 t.2) (slotEv_zero (prism p) t.1 t.2)
    (bracket_mem p x) (bracket_ne_zero p hx) hn.le (show j+n ≤ j+n+1 by omega)
  exact refine_jet (prism p) (algebraMap (prism p).A ((prism p).R E)) t.1
    (slotEv (prism p) t.1 t.2) (slotXi (prism p) t.1 t.2)
    (slotEv_incl (prism p) t.1 t.2) (slotEv_norm (prism p) t.1 t.2)
    (slotEv_zero (prism p) t.1 t.2) (bracket_mem p x) (bracket_ne_zero p hx)
    (Nat.pos_of_ne_zero hj) he (regular_p p ((prism p).R E) hx)

theorem slot_killed (hx : x ≠ 0) (L : ℕ)
    (hL : 0 < j → ∃ n : ℕ, (p.val:ℝ)^t.1 * nu p x ≤ (n:ℝ) * Real.log p.val ∧ j+n-1 ≤ L) :
    ∀ y : cutSlot (cutoff p ((prism p).R E) x) (slotXi (prism p) t.1 t.2) j, (p.val:((prism p).R E))^L • y = 0 := by
  by_cases hj : j = 0
  · subst j
    let := cutSlot_zero (cutoff p ((prism p).R E) x) (slotXi (prism p) t.1 t.2)
    exact fun _ => Subsingleton.elim _ _
  obtain ⟨n,hn,hbound⟩ := hL (Nat.pos_of_ne_zero hj)
  obtain ⟨η,he⟩ := top_multiplier (prism p) (algebraMap (prism p).A ((prism p).R E)) t.1
    (slotEv (prism p) t.1 t.2) (slotXi (prism p) t.1 t.2)
    (slotEv_incl (prism p) t.1 t.2) (slotEv_zero (prism p) t.1 t.2)
    (bracket_mem p x) (bracket_ne_zero p hx) (precision_units p t.1 x n hn)
    (show j+n ≤ L+1 by omega)
  exact power_kills he

end
end Erdos366.FiniteImage
