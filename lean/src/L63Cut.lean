import L63One
import L63Alg
import L63Layer

/-! At the top cutoff there is one multiplier. Its congruence descends to
every smaller cutoff, where the layer and kernel computations use it. -/
namespace Global366.Jet.L63
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
open OAI.NumberTheory.Transcendence.Arith.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} (F : Fontaine p)

variable {S : Type} [CommRing S] (up : F.A →+* S) (s : ℤ)
    (ev : S →+* ℂ_[p]) (ξ : S)
    (hup : ∀ a : F.A, ev (up a) = evalA F s a)
    (hb : ∀ x, ‖ev x‖ ≤ 1) (hξ : ∀ x, ev x = 0 ↔ ξ ∣ x)

include hup hξ in
theorem top_multiplier {t : F.A} (ht : t ∈ F.T) (ht0 : t ≠ 0)
    {n j L : ℕ} (h : (p.val:ℝ)^s * ord p (F.θ t) ≤ (n:ℝ)) (hL : j + n ≤ L + 1) :
    ∃ η : S, up t ∣ (p.val : S)^L - η * ξ^j := by
  obtain ⟨P,_,he,hd⟩ := lift_divisible F s ht ht0 h
  have hx : ξ ∣ (p.val:S) - up P := by
    rw [← hξ, map_sub, map_natCast, hup, he, sub_self]
  exact multiplier hx (by rw [← map_pow]; exact map_dvd up hd) hL

include hup hb hξ in
theorem refine_jet {t : F.A} (ht : t ∈ F.T) (ht0 : t ≠ 0)
    {j L : ℕ} (hj : 0 < j) {η : S}
    (he : up t ∣ (p.val:S)^L - η * ξ^j)
    (hc : ∀ a, up t ∣ (p.val:S) * a → up t ∣ a) :
    RRefined F up (S ⧸ Ideal.span ({up t,ξ^j} : Set S)) ((j:ℝ)*ord p (F.θ t)) :=
  layers F up (regular_parameter hc he hj) (one_layer F up s ev ξ hup hb hξ ht ht0) j

open L62

/-- A shifted slot rescales the valuation of every bracket by p^s, in natural units. -/
theorem shift_log (p : Nat.Primes) (s : ℤ) (z : Tilt p) :
    -Real.log ‖evalA (prism p) s (bracket p z)‖ = (p.val:ℝ)^s * nu p z := by
  rw [nu_eq, val0_bracket, ← mul_assoc, ← shift_order _ _ (bracket_mem p z), ord,
    div_mul_cancel₀ _ (log_pos p).ne']

theorem cutoff_dvd (p : Nat.Primes) {z w : Tilt p} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : nu p z ≤ nu p w) : bracket p z ∣ bracket p w := by
  rw [nu_eq,nu_eq,val0_bracket,val0_bracket,
    mul_le_mul_iff_left₀ (log_pos p)] at h
  exact teich_dvd (prism p) (bracket_mem p z) (bracket_ne_zero p hz)
    (bracket_mem p w) (bracket_ne_zero p hw) h

theorem precision_units (p : Nat.Primes) (s : ℤ) (w : Tilt p) (n : ℕ)
    (h : (p.val:ℝ)^s * nu p w ≤ (n:ℝ) * Real.log p.val) :
    (p.val:ℝ)^s * ord p ((prism p).θ (bracket p w)) ≤ (n:ℝ) := by
  rw [nu_eq, val0_bracket, ← mul_assoc, mul_le_mul_iff_left₀ (log_pos p)] at h
  exact h

theorem regular_p (p : Nat.Primes) (R : Type) [CommRing R]
    [Algebra (prism p).A R] [Module.Free (prism p).A R] {z : Tilt p} (hz : z ≠ 0) :
    ∀ a : R, algebraMap (prism p).A R (bracket p z) ∣ (p.val:R) * a →
      algebraMap (prism p).A R (bracket p z) ∣ a := by
  have h := free_regular R (fun _ => regular_mod (p_prime p)
    (p_not_dvd p (bracket p z) (bracket_mem p z) (bracket_ne_zero p hz)))
  rw [map_natCast] at h
  exact h

end
end Global366.Jet.L63
