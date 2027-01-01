import BO78Cover
import BO78Matrix

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
open scoped Classical
open OAI.NumberTheory.Beal.Cone
open Erdos366.AgreeGate Erdos366.VectorGate Erdos366.JointGate
open Erdos366.QuotientTerm Erdos366.SiteGate Erdos366.ReplaceGate
variable {O V β : Type} [CommRing O] {b : ℕ} {A : Sites O V b}
    {M : β → Matrix (Fin b) (Fin b) O} {L : β → Set (Fin b → O)}
    {d : β → V → ℕ} {n : V → ℕ}
    {S : Shape} {δ : ℝ} {J : Sector} {tag : β → Sector} {s : Tree β Unit}

def firstLeaf : Tree β Unit → β
  | .leaf _ i => i
  | .node _ _ l _ => firstLeaf l

/-- Even without number-field approximation, one leaf with a full set of
labels gives simultaneous approximation for every truncation. -/
theorem from_leaf [Fintype V] (a : Labels A M L d)
    (q : Aligned S δ J n tag d s) (hn : ∀ v, 0 < n v) (k : V → ℕ) :
    Function.Surjective (reduction A k) := by
  have pos (v : V) : 0 < d (firstLeaf s) v := by
    obtain ⟨_,_,_,i⟩ := q.2.2.2 v
    have w := (counts i (firstLeaf s)).2
    exact Nat.pos_of_ne_zero fun h => (hn v).not_ge (by simpa [h] using w)
  exact all_lengths A (at_one A pos (leaf_onto A M L a (firstLeaf s))) k

theorem letter_size [Fintype V] (a : Labels A M L d) (i : β) :
    Real.log (Nat.card ↥(L i)) = size (fields A) (d i) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (a i)),log_card]

theorem sum_size [Fintype V] [Fintype β] (a : Labels A M L d)
    (q : Aligned S δ J n tag d s) :
    ∑ i, Real.log (Nat.card ↥(L i)) = size (fields A) n := by
  simp only [letter_size a,size]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨_,_,_,idx⟩ := q.2.2.2 v
  rw [← Finset.sum_mul,mass_one idx]

theorem balance [Fintype V] [Fintype β] (a : Labels A M L d)
    (q : Aligned S δ J n tag d s) :
    Real.log (Nat.card (Batch (localData A) n)) = ∑ i, Real.log (Nat.card ↥(L i)) := by
  rw [log_card,sum_size a q]

end
end Erdos366.RingGate
