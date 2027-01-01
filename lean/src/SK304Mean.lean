import SK278End
import SK243End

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
open scoped BigOperators
variable (T : Family E) (D : Mesh) (i : S) (σ τ : Gal(E/ℚ))

/-- A class average of the actual order table on a single cell. -/
def entry304 (φ : Gal(E/ℚ)) (m : ℕ) :=
  𝔼 r : Gal(E/ℚ), (port249 d D i σ (r*φ*r⁻¹) m : ℝ)

omit [IsGalois ℚ E] in
theorem prime304 {s ρ : ℝ} (hs : 0 < s) (hr : 1 < ρ) (p : Nat.Primes)
    {m : ℕ} (hm : resonant D s ρ p m)
    (hc : ∀ v : PPlace E p.val, ∀ r : Gal(E/ℚ),
      frob (r • v.val) = r * frob v.val * r⁻¹) :
    (∑ v : PPlace E p.val, v.val.place.weight *
      ((scalarQ183 d D i σ s ρ v.val : ℝ) * Real.log p.val)) =
    ∑ v : PPlace E p.val, v.val.place.weight *
      (entry304 d D i σ (frob v.val) m * Real.log p.val) := by
  let F := fun v : FinPlace E => (scalarQ183 d D i σ s ρ v : ℝ) * Real.log p.val
  let Z := ∑ v : PPlace E p.val, v.place.weight * F v.val
  change Z = _
  calc
    Z = (𝔼 _r : Gal(E/ℚ), Z) := by rw [Fintype.expect_const]
    _ = ∑ v : PPlace E p.val, v.place.weight * (𝔼 r : Gal(E/ℚ), F (r • v.val)) := by
      simp only [Fintype.expect_eq_sum_div_card,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
      symm
      rw [Finset.sum_comm]
      exact congrArg (· / _) (Finset.sum_congr rfl fun r _ => rotate243 p r F)
    _ = _ := by
      refine Finset.sum_congr rfl fun v _ => congrArg (v.place.weight * ·) ?_
      rw [entry304,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
        div_mul_eq_mul_div,Finset.sum_mul]
      refine congrArg (· / _) (Finset.sum_congr rfl fun r _ => ?_)
      have hm' : resonant D s ρ (r • v.val).resPrime m := by
        rw [FinPlace.resPrime_smul,show v.val.resPrime = p from Subtype.ext v.property]
        exact hm
      dsimp only [F]
      rw [scalarOn183 d D i σ hs hr _ m hm',hc]
      rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.entry304
#print axioms Erdos366.Skeleton.Neutral.prime304
