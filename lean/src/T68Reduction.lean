import T68Depth

namespace Erdos366.Tile
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob

variable {q : Nat.Primes} (G : Fontaine.Branch q E)

abbrev Alphabet (j : ℕ) := 𝓞 E ⧸ (place G).asIdeal ^ j

instance finite_alphabet (j : ℕ) : Finite (Alphabet G j) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ (place G).ne_bot)

theorem alphabet_card (j : ℕ) :
    Nat.card (Alphabet G j) = (q.val ^ (place G).f) ^ j := by
  have h := (place G).absNorm_eq
  rw [place_prime] at h
  rw [← h,← map_pow,Ideal.absNorm_apply,Submodule.cardQuot_apply]

theorem lies_below (hj : j ≤ (place G).e * L) :
    (↑(q.val^L) : 𝓞 E) ∈ (place G).asIdeal ^ j := by
  apply Ideal.pow_le_pow_right hj
  have hp : ((place G).resPrime.val : 𝓞 E) ∈ (place G).asIdeal ^ (place G).e := by
    rw [FinPlace.mem_pow_iff,RingOfIntegers.coe_eq_algebraMap,map_natCast,
      FinPlace.abv_resPrime,zpow_neg,zpow_natCast,FinPlace.step_pow_e]
  rw [place_prime] at hp
  rw [Nat.cast_pow,pow_mul]
  exact Ideal.pow_mem_pow hp _

def project (hj : j ≤ (place G).e * L) : ModO E (q.val^L) →+* Alphabet G j :=
  ModO.lift (Ideal.Quotient.mk _) (by
    rw [← map_natCast (Ideal.Quotient.mk _),Ideal.Quotient.eq_zero_iff_mem]
    exact lies_below G hj)

theorem project_mod (hj : j ≤ (place G).e * L) (a : 𝓞 E) :
    project G hj (modO (q.val^L) a) = Ideal.Quotient.mk _ a :=
  ModO.lift_modO _ _ _

theorem project_onto (hj : j ≤ (place G).e * L) : Function.Surjective (project G hj) := by
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨modO _ a,project_mod G hj a⟩

theorem in_range (hj : j ≤ L) : j ≤ (place G).e * L :=
  hj.trans (Nat.le_mul_of_pos_left _ (place G).e_pos)

end
end Erdos366.Tile
