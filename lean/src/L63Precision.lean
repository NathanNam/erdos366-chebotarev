import L63Cut

/-! Uniform precision for a slot. This file only uses the evaluation and the
free extension. L63End supplies both from the actual number field. -/
namespace Global366.Jet.L63
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
open OAI.NumberTheory.Transcendence.Arith.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable (p : Nat.Primes)
open L62

variable {S : Type} [CommRing S] [Algebra (prism p).A S]

/-- Length over A, by restriction of scalars, in the units of Lemma 6.2. -/
def aLength (S : Type) [CommRing S] [Algebra (prism p).A S]
    (M : Type) [AddCommGroup M] [Module S M] : ℝ :=
  let _ := Module.compHom M (algebraMap (prism p).A S)
  lam p M

abbrev cutoff (S : Type) [CommRing S] [Algebra (prism p).A S] (z : Tilt p) : S :=
  algebraMap (prism p).A S (bracket p z)

/-- Three conclusions at each smaller cutoff. The last equality is in the
ideal lattice of the actual quotient ring. -/
def AtCut (ξ η : S) (j L : ℕ) (z : Tilt p) (x : ℝ) : Prop :=
  let Q := S ⧸ Ideal.span ({cutoff p S z, ξ^j} : Set S)
  let I := Ideal.span ({(p.val:S)^L, cutoff p S z} : Set S)
  (∀ a : Q, ((p.val:S)^L) • a = 0) ∧ aLength p S Q = (j:ℝ) * x ∧
    LinearMap.ker (LinearMap.mulLeft (S ⧸ I) (Ideal.Quotient.mk I η)) =
      Ideal.span ({Ideal.Quotient.mk I (ξ^j)} : Set (S ⧸ I))

theorem length_of_refinement (S : Type) [CommRing S] [Algebra (prism p).A S]
    (M : Type) [AddCommGroup M] [Module S M] (j : ℕ) (z : Tilt p)
    (h : RRefined (prism p) (algebraMap (prism p).A S) M
      ((j:ℝ) * ord p ((prism p).θ (bracket p z)))) :
    aLength p S M = (j:ℝ) * nu p z := by
  let _ := Module.compHom M (algebraMap (prism p).A S)
  change length (prism p) M * Real.log p.val = _
  rw [(refined_sized (prism p) (M := M) h).eq_length, mul_assoc, nu_eq, val0_bracket]

variable [Module.Free (prism p).A S]
    (s : ℤ) (ev : S →+* ℂ_[p]) (ξ : S)
    (hup : ∀ a, ev (algebraMap (prism p).A S a) = evalA (prism p) s a)
    (hb : ∀ x, ‖ev x‖ ≤ 1) (hξ : ∀ x, ev x = 0 ↔ ξ ∣ x)

include hup hb hξ in
theorem at_cut {η : S} {j L : ℕ} (hj : 0 < j) {z : Tilt p} (hz : z ≠ 0)
    (he : cutoff p S z ∣ (p.val:S)^L - η * ξ^j) :
    AtCut p ξ η j L z (nu p z) := by
  have hc := regular_p p S hz
  have hr := refine_jet (prism p) (algebraMap (prism p).A S) s ev ξ hup hb hξ
    (bracket_mem p z) (bracket_ne_zero p hz) hj he hc
  exact ⟨power_kills he, length_of_refinement p S _ j z hr, kernel_eq hc he⟩

include hup hb hξ in
theorem uniform_precision (j n L : ℕ) (hj : 0 < j)
    (w : Tilt p) (hw : w ≠ 0)
    (hX : (p.val:ℝ)^s * nu p w ≤ (n:ℝ) * Real.log p.val) (hL : j+n-1 ≤ L) :
    ∃ η : S, cutoff p S w ∣ (p.val:S)^L - η * ξ^j ∧
      ∀ z : Tilt p, z ≠ 0 → nu p z ≤ nu p w → AtCut p ξ η j L z (nu p z) := by
  obtain ⟨η,he⟩ := top_multiplier (prism p) (algebraMap (prism p).A S) s ev ξ hup hξ
    (bracket_mem p w) (bracket_ne_zero p hw) (j := j) (L := L)
    (precision_units p s w n hX) (by omega)
  refine ⟨η,he,?_⟩
  intro z hz h
  exact at_cut p s ev ξ hup hb hξ hj hz ((map_dvd (algebraMap (prism p).A S)
    (cutoff_dvd p hz hw h)).trans he)

end
end Global366.Jet.L63
