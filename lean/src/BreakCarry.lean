import BreakAffine
import SourceCarry

/-! Use the prescribed shifted carries with a common arbitrary cutoff.
No restrictions on the number or locations of their additional jumps. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

open FiniteSource
variable {G I : Type}

def truncatedAt (M : ℝ) (j : G → ℝ) (l r X : ℝ) : Profile G := fun g u =>
  if u ∈ Set.Ico 1 X then (carryAt M (j g) l r u).toNat else 0

theorem truncated_affine (M : ℝ) (j : G → ℝ) (l r X : ℝ) :
    truncatedAt M j l r X =
      affineBit (1/(M*r)) (1/(M*l)-1/(M*r)) (fun g => 1-j g/M) X := by
  funext g u
  have h₁ : 1/(M*r)+(1/(M*l)-1/(M*r)) = 1/(M*l) := by ring
  have h₂ (z : ℝ) : 1/z * u = u/z := by ring
  simp only [truncatedAt,affineBit,carryAt,shifted,h₁,sub_mul,h₂]

theorem common_mesh [Fintype G] [Fintype I] {X : ℝ} (hx : 192 ≤ X)
    (M : ℝ) (j : I → G → ℝ) (l r : I → ℝ)
    (hm : 2 < M) (hl : ∀ i, 1 ≤ l i) (hr : ∀ i, l i < r i) :
    ∃ D : Mesh, D.z 0 = 1 ∧ D.z D.N = X ∧
      (∀ i, D.Step (truncatedAt M (j i) (l i) (r i) X)) ∧
      (∀ q : Profile G, grid.Step q → D.Step q) := by
  have hM : 0 < M := by linarith
  have hL (i : I) : 0 < l i := zero_lt_one.trans_le (hl i)
  have h₁ (i : I) : 0 < 1/(M*r i) :=
    one_div_pos.mpr (mul_pos hM ((hL i).trans (hr i)))
  have h₂ (i : I) : 0 < 1/(M*l i)-1/(M*r i) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (mul_pos hM (hL i))
      (mul_lt_mul_of_pos_left (hr i) hM))
  simp_rw [truncated_affine]
  exact affine_mesh hx _ _ _ h₁ h₂

theorem truncated_binary (M : ℝ) (j : G → ℝ) (l r X : ℝ) (g : G) (u : ℝ) :
    truncatedAt M j l r X g u ≤ 1 := by
  unfold truncatedAt
  split
  · rcases carry_binary M (j g) l r u with h | h <;> rw [h] <;> decide
  · decide

theorem truncated_core {M l r X u : ℝ} (j : G → ℝ) (g : G)
    (hm : 2 < M) (hj : 1 ≤ j g) (hb : j g < M)
    (hl : 1 ≤ l) (hr : l < r) (hu : 0 ≤ u) (ht : u < M-1) (hX : u < X) :
    truncatedAt M j l r X g u = if j g*l ≤ u ∧ u < j g*r then 1 else 0 := by
  unfold truncatedAt
  rw [carry_core hm hj hb hl hr hu ht]
  by_cases hv : 1 ≤ u
  · rw [ite_eq_left (show u ∈ Set.Ico 1 X from ⟨hv,hX⟩)]
    split <;> rfl
  · have hh : 1 ≤ j g*l := one_le_mul_of_one_le_of_one_le hj hl
    rw [ite_eq_right (show u ∉ Set.Ico 1 X from fun h => hv h.1),
      ite_eq_right (show ¬(j g*l ≤ u ∧ u < j g*r) from fun h => hv (hh.trans h.1))]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms truncated_affine
#print axioms common_mesh
#print axioms truncated_binary
#print axioms truncated_core
