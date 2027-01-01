import T68Reduction

namespace Erdos366.Scale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open NumberField
open Erdos366.Columns Erdos366.Jets Erdos366.Action Erdos366.Cyclic
open Erdos366.Rho Erdos366.Sep Erdos366.Frob Erdos366.Tile
variable {E : Type} [Field E] [NumberField E] {ℓ j L : ℕ}
variable {q : Nat.Primes} (G : Fontaine.Branch q E)

/-- The order filtration on global integers read through the chosen branch. -/
theorem norm_mem (y : 𝓞 E) (ℓ : ℕ) :
    y ∈ (Tile.place G).asIdeal ^ ℓ ↔ ‖G y‖ ≤ radius G ^ ℓ := by
  rw [FinPlace.mem_pow_iff,Tile.place,PPlace.abv_ofHom,zpow_neg,zpow_natCast,radius,inv_pow]

theorem global_norm (y : 𝓞 E) (hy : y ∈ (Tile.place G).asIdeal ^ ℓ)
    (hn : y ∉ (Tile.place G).asIdeal ^ (ℓ+1)) :
    ‖G y‖ = radius G ^ ℓ := by
  have hne : (y : E) ≠ 0 := by
    intro h
    have hy0 : y = 0 := Subtype.ext h
    exact hn (hy0.symm ▸ Ideal.zero_mem _)
  rw [FinPlace.mem_pow_iff,FinPlace.abv_eq_step _ hne,
    (zpow_right_strictMono₀ (Tile.place G).one_lt_step).le_iff_le] at hy hn
  rw [← PPlace.abv_ofHom q]
  change (Tile.place G).abv (y : E) = (Tile.place G).step⁻¹ ^ ℓ
  rw [FinPlace.abv_eq_step _ hne,inv_pow,← zpow_natCast,← zpow_neg]
  congr 1
  omega

theorem exact_order_of_norm (y : 𝓞 E) (hy : ‖G y‖ = radius G ^ ℓ) :
    y ∈ (Tile.place G).asIdeal ^ ℓ ∧ y ∉ (Tile.place G).asIdeal ^ (ℓ+1) := by
  rw [norm_mem G y,norm_mem G y,hy,pow_succ]
  exact ⟨le_rfl,(mul_lt_of_lt_one_right (pow_pos (radius_pos G) ℓ) (radius_lt_one G)).not_ge⟩

theorem prime_power_norm (L : ℕ) :
    ‖G ((↑(q.val^L) : 𝓞 E) : E)‖ = radius G ^ ((Tile.place G).e * L) := by
  rw [← PPlace.abv_ofHom q, RingOfIntegers.coe_eq_algebraMap,map_natCast,Nat.cast_pow,
    map_pow,PPlace.abv_p,radius,Tile.place,pow_mul,inv_pow (PPlace.ofHom q G).val.step,FinPlace.step_pow_e,
    (PPlace.ofHom q G).property]

/-- Clear a denominator away from w without requiring the global ideal w to be principal. -/
theorem denominator (y : 𝓞 E) (hy : y ∈ (Tile.place G).asIdeal ^ ℓ)
    (hn : y ∉ (Tile.place G).asIdeal ^ (ℓ+1)) :
    ∃ d : 𝓞 E, d ∉ (Tile.place G).asIdeal ∧
      ∀ x ∈ (Tile.place G).asIdeal ^ ℓ, y ∣ x*d := by
  rw [← Ideal.span_singleton_le_iff_mem] at hy
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hy
  have h : ¬ J ≤ (Tile.place G).asIdeal := by
    intro hle
    apply hn
    rw [← Ideal.span_singleton_le_iff_mem,hJ,pow_succ]
    exact Ideal.mul_mono le_rfl hle
  rw [SetLike.le_def] at h
  push Not at h
  obtain ⟨d,hd,hnd⟩ := h
  refine ⟨d,hnd,fun x hx => ?_⟩
  rw [← Ideal.mem_span_singleton,hJ]
  exact Ideal.mul_mem_mul hx hd

end
end Erdos366.Scale
