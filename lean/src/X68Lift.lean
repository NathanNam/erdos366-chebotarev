import X68LiftOrder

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
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
local notation "A" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G)
local notation "F" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E (Tile.place G)

/-- A single global lift with exact order and the given residue class.
Using max(ℓ+1,eL) works also when the class modulo p^L is zero. -/
theorem exact_lift (u : A) (hu : Valued.v (algebraMap A F u) = exp (-1 : ℤ)) (L : ℕ)
    (b : A) (hb : Valued.v (algebraMap A F b) = exp (-(ℓ:ℤ))) :
    ∃ y : 𝓞 E, ‖G y‖ = radius G ^ ℓ ∧
      localProject G (le_refl ((Tile.place G).e * L)) u hu (modO (q.val^L) y) =
        Ideal.Quotient.mk _ b := by
  let N := max (ℓ+1) ((Tile.place G).e * L)
  obtain ⟨y,hy⟩ := local_approx (Tile.place G) u hu N b
  have hp (s : ℕ) (hs : s ≤ N) : algebraMap (𝓞 E) A y - b ∈ Ideal.span ({u^s} : Set A) := by
    rw [local_pow _ u hu] at hy ⊢
    exact hy.trans (exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hs)))
  refine ⟨y,global_norm G y ?_ ?_,?_⟩
  · rw [← map_local_pow (Tile.place G) u hu]
    have h : b ∈ Ideal.span ({u^ℓ} : Set A) := by
      rw [local_pow _ u hu,hb]
    simpa only [sub_add_cancel] using add_mem (hp ℓ ((Nat.le_succ ℓ).trans (le_max_left ..))) h
  · rw [← map_local_pow (Tile.place G) u hu]
    intro h
    have hb' : b ∈ Ideal.span ({u^(ℓ+1)} : Set A) := by
      simpa only [sub_sub_cancel] using sub_mem h (hp (ℓ+1) (le_max_left ..))
    rw [local_pow _ u hu,hb,exp_le_exp] at hb'
    omega
  · rw [localProject_mod,← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact hp _ (le_max_right ..)

end
end Erdos366.Scale
