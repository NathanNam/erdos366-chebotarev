import SK243Area
import SK243Rotate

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
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))
omit [IsGalois ℚ E] in
theorem weighted243 {ρ M : ℝ} (hm : ∀ φ, M ≤ orbit243 d D i σ φ ρ)
    (p : Nat.Primes)
    (hc : ∀ v : PPlace E p.val, ∀ r : Gal(E/ℚ),
      frob (r • v.val) = r * frob v.val * r⁻¹) :
    M ≤ ∑ v : PPlace E p.val, v.place.weight * area224 d D i ((frob v.val)⁻¹*σ) ρ := by
  let F := fun v : FinPlace E => area224 d D i ((frob v)⁻¹*σ) ρ
  let Z := ∑ v : PPlace E p.val, v.place.weight * F v.val
  calc
    M = ∑ v : PPlace E p.val, v.place.weight * M := by
      rw [← Finset.sum_mul,Global366.sum_weights,one_mul]
    _ ≤ ∑ v : PPlace E p.val, v.place.weight * (𝔼 r : Gal(E/ℚ), F (r • v.val)) := by
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
      simp only [F,hc]
      exact hm (frob v.val)
    _ = (𝔼 _r : Gal(E/ℚ), Z) := by
      simp only [Fintype.expect_eq_sum_div_card,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
      rw [Finset.sum_comm]
      exact congrArg (· / _) (Finset.sum_congr rfl fun r _ => rotate243 p r F)
    _ = _ := by rw [Fintype.expect_const]

omit [IsGalois ℚ E] in
theorem perPrime243 {ρ M : ℝ} (hr : 1 < ρ)
    (hm : ∀ φ, M ≤ orbit243 d D i σ φ ρ) (j L : ℕ)
    (p : Nat.Primes) (hp : ρ^j / D.z 0 < p.val)
    (hq : (p.val:ℝ) ≤ ρ^(j+L)/D.z D.N)
    (hc : ∀ v : PPlace E p.val, ∀ r : Gal(E/ℚ),
      frob (r • v.val) = r * frob v.val * r⁻¹) :
    M * (Real.log p.val / p.val) ≤ (1-1/ρ) *
      ∑ k ∈ Finset.range L, ∑ v : PPlace E p.val,
        v.place.weight * ((scalarQ183 d D i σ (ρ^(j+k)) ρ v.val : ℝ) * Real.log p.val) / ρ^(j+k) := by
  have hpos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hl := div_nonneg (Real.log_natCast_nonneg p.val) hpos.le
  apply le_trans (mul_le_mul_of_nonneg_right (weighted243 d D i σ hm p hc) hl)
  rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have he : v.val.resPrime = p := Subtype.ext v.property
  have ht := perPlace224 d D i σ hr j L v.val (by rw [he]; exact hp) (by rw [he]; exact hq)
  rw [he] at ht
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hl) v.place.weight_pos.le)
  apply le_of_eq
  rw [mul_assoc (1-1/ρ),Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow := pow_pos (zero_lt_one.trans hr) (j+k)
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weighted243
#print axioms Erdos366.Skeleton.Neutral.perPrime243
