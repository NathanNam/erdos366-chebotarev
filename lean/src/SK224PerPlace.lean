import SK224Profile
import SK224Cells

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
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- The label of a place is fixed across the whole run. The loss
from both ends of each mesh cell is included in area224. -/
theorem perPlace224 {ρ : ℝ} (hr : 1 < ρ) (j L : ℕ)
    (v : FinPlace E) (ha : ρ^j / D.z 0 < v.resPrime.val)
    (hb : (v.resPrime.val:ℝ) ≤ ρ^(j+L)/D.z D.N) :
    area224 d D i ((frob v)⁻¹ * σ) ρ ≤
      (1-1/ρ) * ∑ k ∈ Finset.range L,
        (scalarQ183 d D i σ (ρ^(j+k)) ρ v : ℝ) * (v.resPrime.val/ρ^(j+k)) := by
  let q := fun m : ℕ => (d.scalar i ((frob v)⁻¹ * σ) ((D.z m + D.z (m+1))/2):ℝ)
  let f := fun (m k : ℕ) => if resonant D (ρ^(j+k)) ρ v.resPrime m
    then (v.resPrime.val:ℝ)/ρ^(j+k) else 0
  calc
    _ ≤ ∑ m ∈ Finset.range D.N, q m * ((1-1/ρ) * ∑ k ∈ Finset.range L, f m k) :=
      Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
        (cell224 D (Finset.mem_range.mp hm) hr j L v.resPrime ha hb) (Nat.cast_nonneg _)
    _ = (1-1/ρ) * ∑ m ∈ Finset.range D.N, ∑ k ∈ Finset.range L, q m * f m k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum,mul_left_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      exact congrArg ((1-1/ρ) * ·) (Finset.sum_congr rfl fun k _ =>
        sumScalar224 d D i σ (pow_pos (zero_lt_one.trans hr) _) hr v)

omit [IsGalois ℚ E] in
theorem perPrime224 {ρ M : ℝ} (hr : 1 < ρ)
    (hm : ∀ g, M ≤ area224 d D i g ρ) (j L : ℕ)
    (p : Nat.Primes) (hp : ρ^j / D.z 0 < p.val)
    (hq : (p.val:ℝ) ≤ ρ^(j+L)/D.z D.N) :
    M * (Real.log p.val / p.val) ≤ (1-1/ρ) *
      ∑ k ∈ Finset.range L, ∑ v : PPlace E p.val,
        v.place.weight * ((scalarQ183 d D i σ (ρ^(j+k)) ρ v.val : ℝ) * Real.log p.val) / ρ^(j+k) := by
  have hpos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hl := div_nonneg (Real.log_natCast_nonneg p.val) hpos.le
  rw [Finset.sum_comm,Finset.mul_sum]
  nth_rw 1 [← one_mul (M * _),← Global366.sum_weights E p,Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have he : v.val.resPrime = p := Subtype.ext v.property
  have ht := perPlace224 d D i σ hr j L v.val (by rw [he]; exact hp) (by rw [he]; exact hq)
  rw [he] at ht
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((hm _).trans ht) hl) v.place.weight_pos.le)
  apply le_of_eq
  rw [mul_assoc (1-1/ρ),Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow := pow_pos (zero_lt_one.trans hr) (j+k)
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.perPlace224
#print axioms Erdos366.Skeleton.Neutral.perPrime224
