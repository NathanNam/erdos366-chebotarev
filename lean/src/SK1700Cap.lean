import SK1696End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Rho
open Finset
set_option maxHeartbeats 500000
omit [IsGalois ℚ E]

theorem finiteCap1700 {A : Type} [Finite A] (p : Nat.Primes) (D : A → Band) (H : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ r s : ℕ, N ≤ p.val^(s-r) →
      ∀ x, (D x).hi * H ≤ Erdos366.Rho.top p N r s := by
  have hp : 0 < Real.log (p.val:ℝ) :=
    Real.log_pos (by exact_mod_cast p.property.one_lt)
  have enough : ∀ᶠ N : ℕ in atTop, ∀ x, (D x).hi * H / Real.log p.val ≤ (N:ℝ) :=
    Filter.eventually_all.mpr fun x => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [enough] with N cap r s hn x
  unfold Erdos366.Rho.top
  rw [min_eq_left (by exact_mod_cast hn : (N:ℝ) ≤ (p.val:ℝ)^(s-r))]
  exact (div_le_iff₀ hp).mp (cap x)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.finiteCap1700
