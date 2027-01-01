import AF21Read

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

variable (pos : ι → Fin m) (τ : ι → Layer.Slot p E)

def Distinct : Prop := ∀ i j, pos i = pos j → τ i = τ j → i = j

omit [NumberField E] [IsGalois ℚ E] in
theorem part_inj (ht : Distinct pos τ) (a : Fin m) :
    Function.Injective (part pos τ a) := by
  intro i j hij
  exact Subtype.ext (ht i.val j.val (i.property.trans j.property.symm) hij)

variable [DecidableEq ι]

theorem bump_here (k : ι → ℕ) (i : ι) :
    part pos (bump k i) (pos i) = bump (part pos k (pos i)) (centre pos i) := by
  funext j
  simp only [part,bump,centre,Subtype.ext_iff]

theorem bump_else (k : ι → ℕ) (i : ι) (a : Fin m) (ha : a ≠ pos i) :
    part pos (bump k i) a = part pos k a := by
  funext j
  have hn : j.val ≠ i := fun he => ha (j.property.symm.trans (congrArg pos he))
  simp only [part,bump,ite_eq_right hn,Nat.add_zero]

variable [Fintype ι]

def total (k : ι → ℕ) : ℝ := ∑ a, pairs (part pos τ a) (part pos k a)

theorem total_step (k : ι → ℕ) (i : ι) :
    total pos τ (bump k i) = total pos τ k +
      dots (part pos k (pos i)) (edge (part pos τ (pos i)) (centre pos i)) := by
  have he : (∑ a ∈ Finset.univ.erase (pos i),
      pairs (part pos τ a) (part pos (bump k i) a)) =
      ∑ a ∈ Finset.univ.erase (pos i), pairs (part pos τ a) (part pos k a) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [bump_else pos k i a (Finset.mem_erase.mp ha).1]
  unfold total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (pos i)),he,bump_here,pairs_bump,
    ← add_assoc,Finset.sum_erase_add _ _ (Finset.mem_univ (pos i))]

end
end Erdos366.Fibres
