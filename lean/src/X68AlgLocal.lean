import X68AlgNorm
import X68AlgPair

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
variable [IsGalois ℚ E] {z : Tilt q}

/-- Elements prime to the place are units modulo every parameter power. -/
theorem invert_at (d : 𝓞 E) (hd : d ∉ (Tile.place G).asIdeal) (j : ℕ) :
    1 ∈ Ideal.span ({rightO q d,monomial q G j} : Set ((prism q).R E)) := by
  have he : ‖G d‖ = 1 := by
    rw [← PPlace.abv_ofHom q, FinPlace.abv_eq_one_iff]
    exact hd
  have hx := compare_eval (actual 0 G) 1 (rightO q d)
    (by rw [map_one,norm_one,evaluated,he])
  have h := span_power hx (show 1+j ≤ j+1 by omega)
  rw [one_pow,pow_one] at h
  exact h

/-- Divisibility in the local ring implies divisibility modulo arbitrary powers
of the slot parameter on the whole tensor ring. -/
theorem divide_at (j : ℕ) (x y : 𝓞 E) (hx : x ∈ (Tile.place G).asIdeal ^ ℓ)
    (hy : ‖G y‖ = radius G ^ ℓ) :
    rightO q x ∈ Ideal.span ({rightO q y,monomial q G j} : Set ((prism q).R E)) := by
  obtain ⟨hy',hn⟩ := exact_order_of_norm G y hy
  obtain ⟨d,hd,hdy⟩ := denominator G y hy' hn
  apply cancel_coprime (invert_at G d hd j)
  rw [← map_mul]
  exact map_dvd (rightO q) (hdy x hx)

/-- Full-precision kernel at the selected factor. -/
theorem kernel (j : ℕ) (y : 𝓞 E) (hy : y ∈ (Tile.place G).asIdeal ^ ((Tile.place G).e * L)) :
    rightO q y ∈ Ideal.span ({((q.val^L : ℕ) : (prism q).R E),monomial q G j} :
      Set ((prism q).R E)) := by
  have h := divide_at G j y _ hy (prime_power_norm G L)
  rw [map_natCast] at h
  exact h

end
end Erdos366.Scale
