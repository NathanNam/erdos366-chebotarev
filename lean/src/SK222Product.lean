import SK221Frames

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


open OAI.NumberTheory.Beal.NeutralSubstitution Erdos366.Skeleton.ShortRows

omit [IsGalois ℚ E] in
theorem divisorBound222 (p : Nat.Primes) (v : PPlace E p.val)
    (m N : ℕ) (h : p.val ^ m ∣ N) :
    v.val.abv (N : E) ≤ ((p.val : ℝ)^m)⁻¹ := by
  obtain ⟨k,rfl⟩ := h
  have hk : v.val.abv (k:E) ≤ 1 := by
    exact v.val.isNonarchimedean.apply_natCast_le_one (map_zero_le v.val.abv 1)
      (map_one v.val.abv)
  have hp : v.val.abv (p.val : E) = (p.val : ℝ)⁻¹ := by
    simpa only [v.property] using v.val.abv_resPrime
  rw [Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,hp,inv_pow]
  exact mul_le_of_le_one_right (by positivity) hk

def edgeProduct222 (N : ℕ) (S : ℕ → Finset Nat.Primes) (q : ℕ → ℕ) :=
  ∏ m ∈ Finset.range N, ∏ p ∈ S m, p.val ^ (q m)

theorem edgePos222 (N : ℕ) (S : ℕ → Finset Nat.Primes) (q : ℕ → ℕ) :
    0 < edgeProduct222 N S q :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun p _ => pow_pos p.property.pos _

theorem edgeFactor222 {N m : ℕ} (S : ℕ → Finset Nat.Primes) (q : ℕ → ℕ)
    {p : Nat.Primes} (hm : m < N) (hp : p ∈ S m) :
    p.val ^ (q m) ∣ edgeProduct222 N S q := by
  show p.val ^ (q m) ∣ ∏ i ∈ Finset.range N, ∏ p ∈ S i, p.val ^ (q i)
  exact dvd_trans (Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val ^ (q m)) hp)
    (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hm))

theorem edgeSize222 (N : ℕ) (S : ℕ → Finset Nat.Primes) (q : ℕ → ℕ) :
    (edgeProduct222 N S q : ℝ) = Real.exp (∑ m ∈ Finset.range N,
      (q m : ℝ) * ∑ p ∈ S m, Real.log p.val) := by
  rw [edgeProduct222,Nat.cast_prod,Real.exp_sum]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Finset.mul_sum,Real.exp_sum,Nat.cast_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [Real.exp_nat_mul,Real.exp_log hp,Nat.cast_pow]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.divisorBound222
#print axioms Erdos366.Skeleton.Neutral.edgeProduct222
#print axioms Erdos366.Skeleton.Neutral.edgePos222
#print axioms Erdos366.Skeleton.Neutral.edgeFactor222
#print axioms Erdos366.Skeleton.Neutral.edgeSize222
