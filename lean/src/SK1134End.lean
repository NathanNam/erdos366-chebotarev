import SK1110End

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


open Erdos366.Noise
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000
variable (b : ℕ) (p : Nat.Primes)

theorem size1134 : size995 p b = gridSize b p := by
  obtain ⟨⟨a,ha,he⟩,hlo,hmin⟩ := grid_size_least b p
  have hl : b^2 ≤ size995 p b := by exact_mod_cast (bounds995 p b).1
  refine le_antisymm ?_ (hmin (index995 p b + 1) (Nat.succ_pos _) hl)
  rw [he]
  cases a with
  | zero => omega
  | succ a =>
    have hb : (b:ℝ)^2 ≤ (Seed.q p a:ℝ) := by
      rw [he] at hlo
      exact_mod_cast hlo
    exact Nat.pow_le_pow_right p.property.pos
      (Nat.succ_le_succ ((bounds995 p b).2.1 a hb))

theorem step1134 : gridSize b p - 1 + 1 = Seed.q p (index995 p b) := by
  rw [← size1134]
  exact Nat.sub_add_cancel (Seed.one_lt_q p _).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.size1134
#print axioms Erdos366.Skeleton.Neutral.step1134
