import SK981End
import OAI.NumberTheory.Beal.Bose.SeedBasic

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


open Finset Real
variable (p : Nat.Primes) (b : ℝ)
set_option maxHeartbeats 5800000

theorem enough995 : ∃ k : ℕ, b^2 ≤ (Seed.q p k : ℝ) := by
  have h : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (b^2) h
  refine ⟨k,?_⟩
  rw [Seed.q,Nat.cast_pow]
  exact hk.le.trans (pow_le_pow_right₀ h.le (Nat.le_succ k))

def index995 := Nat.find (enough995 p b)

def size995 := Seed.q p (index995 p b)

theorem bounds995 :
    b^2 ≤ (size995 p b : ℝ) ∧
    (∀ k, b^2 ≤ (Seed.q p k : ℝ) → index995 p b ≤ k) ∧
    (size995 p b : ℝ) ≤ (p.val : ℝ)*max 1 (b^2) := by
  refine ⟨Nat.find_spec (enough995 p b),fun _ h => Nat.find_min' (enough995 p b) h,?_⟩
  unfold size995
  cases e : index995 p b with
  | zero =>
    rw [Seed.q,zero_add,pow_one]
    exact le_mul_of_one_le_right (by positivity) (le_max_left ..)
  | succ k =>
    have h : (Seed.q p k : ℝ) < b^2 := by
      apply lt_of_not_ge
      intro h
      have h' : index995 p b ≤ k := Nat.find_min' (enough995 p b) h
      omega
    have he : Seed.q p (k+1) = p.val * Seed.q p k := by
      unfold Seed.q
      rw [pow_succ',pow_succ' _ k]
    rw [he,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (h.le.trans (le_max_right ..)) (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.enough995
#print axioms Erdos366.Skeleton.Neutral.index995
#print axioms Erdos366.Skeleton.Neutral.size995
#print axioms Erdos366.Skeleton.Neutral.bounds995
