import BO78Polynomial

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] {b : ℕ} {π : R}

abbrev Extension (b : ℕ) (π : R) := AdjoinRoot (equation b π)

def root (b : ℕ) (π : R) : Extension b π := AdjoinRoot.root (equation b π)
def base (b : ℕ) (π : R) : R →+* Extension b π := AdjoinRoot.of (equation b π)

theorem root_power (b : ℕ) (π : R) : root b π ^ b = base b π π := by
  have h : AdjoinRoot.mk (equation b π) (X ^ b - C π) = 0 := AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at h
  exact h

variable [IsDomain R]
theorem base_injective (h : 0 < b) (π : R) : Function.Injective (base b π) :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_eqn h π) (positive_deg h π)

theorem root_ne (h : 0 < b) (hp : Irreducible π) : root b π ≠ 0 := by
  intro e
  apply hp.ne_zero
  apply base_injective h π
  rw [← root_power,e,zero_pow h.ne',map_zero]

variable [IsDiscreteValuationRing R]
theorem domain (h : 0 < b) (hp : Irreducible π) : IsDomain (Extension b π) :=
  AdjoinRoot.isDomain_of_prime (equation_prime h hp)

theorem base_kernel (hp : Irreducible π) (x : R) : residue R x = 0 ↔ π ∣ x := by
  rw [residue_eq_zero_iff,hp.maximalIdeal_eq,Ideal.mem_span_singleton]

theorem kills (h : 0 < b) (hp : Irreducible π) :
    (equation b π).eval₂ (residue R) 0 = 0 := by
  rw [eval₂_at_zero,constant_eq h,map_neg,(base_kernel hp π).mpr dvd_rfl,neg_zero]

def red (h : 0 < b) (hp : Irreducible π) : Extension b π →+* ResidueField R :=
  AdjoinRoot.lift (residue R) 0 (kills h hp)

theorem red_base (h : 0 < b) (hp : Irreducible π) (x : R) :
    red h hp (base b π x) = residue R x := AdjoinRoot.lift_of (kills h hp)

theorem red_root (h : 0 < b) (hp : Irreducible π) :
    red h hp (root b π) = 0 := AdjoinRoot.lift_root (kills h hp)

theorem red_kernel (h : 0 < b) (hp : Irreducible π) (x : Extension b π) :
    red h hp x = 0 ↔ root b π ∣ x := by
  constructor
  · refine AdjoinRoot.induction_on (equation b π) x ?_
    intro g e
    rw [red,AdjoinRoot.lift_mk,eval₂_at_zero,base_kernel hp] at e
    obtain ⟨c,w⟩ := e
    obtain ⟨f,hf⟩ := X_dvd_sub_C (p := g)
    have a := congrArg (AdjoinRoot.mk (equation b π)) hf
    rw [map_sub,AdjoinRoot.mk_C,map_mul,AdjoinRoot.mk_X,w] at a
    change AdjoinRoot.mk (equation b π) g - base b π (π*c) =
      root b π * AdjoinRoot.mk (equation b π) f at a
    rw [sub_eq_iff_eq_add,map_mul,← root_power] at a
    rw [a]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ h.ne') _)
  · rintro ⟨y,rfl⟩
    rw [map_mul,red_root,zero_mul]

end
end Erdos366.RingGate
