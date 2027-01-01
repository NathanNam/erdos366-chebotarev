import Mathlib.NumberTheory.RamificationInertia.Galois
import S14Radius

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]

variable [IsGalois ℚ E] (g : Fontaine.Branch p E) (v : PPlace E p)

/-- The Galois hypothesis identifies the two invariants on every place over p,
including at ramified primes and after changing the chosen embedding. -/
theorem place_indices :
    (PPlace.ofHom p g).val.f = v.val.f ∧ (PPlace.ofHom p g).val.e = v.val.e := by
  let P := Ideal.span {(p.val : ℤ)}
  have hQ (w : PPlace E p) : w.val.asIdeal.LiesOver P :=
    ⟨by rw [FinPlace.under_int, w.property]⟩
  have := hQ (PPlace.ofHom p g)
  have := hQ v
  exact ⟨Ideal.inertiaDeg_eq_of_isGaloisGroup P (PPlace.ofHom p g).val.asIdeal v.val.asIdeal
      (Gal(E/ℚ)),
    Ideal.ramificationIdx_eq_of_isGaloisGroup P (PPlace.ofHom p g).val.asIdeal v.val.asIdeal
      (Gal(E/ℚ))⟩

theorem radius_at : radius g = v.val.step⁻¹ := by
  rw [radius, FinPlace.step, FinPlace.step, (PPlace.ofHom p g).property, v.property,
    (place_indices g v).2]

theorem radius_log_at :
    Real.log (radius g) = -(Real.log p.val) / (v.val.e : ℝ) := by
  rw [radius_log, (place_indices g v).2]

theorem residue_point_at {d : ℕ} (hd : ¬ v.val.f ∣ d) :
    ∃ b : 𝓞 E, ‖(g b)^(p.val^d) - g b‖ = 1 := by
  exact residue_point g (by rwa [(place_indices g v).1])

theorem radius_bound_at {d : ℕ} (hd : v.val.f ∣ d) (a : 𝓞 E) :
    ‖(g a)^(p.val^d) - g a‖ ≤ v.val.step⁻¹ := by
  rw [← radius_at g v]
  exact radius_bound g (by rwa [(place_indices g v).1]) a

theorem degree_eq (h : Fontaine.Branch p E) :
    (PPlace.ofHom p g).val.f = (PPlace.ofHom p h).val.f :=
  (place_indices g (PPlace.ofHom p h)).1

theorem radius_eq (h : Fontaine.Branch p E) : radius g = radius h :=
  radius_at g (PPlace.ofHom p h)

end
end Erdos366.Sep
