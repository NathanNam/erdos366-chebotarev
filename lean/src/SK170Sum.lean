import SK143Terms

/-! Sum the prefix savings once on each active unprimed letter. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.LeafScale Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Nat.Primes)

/-- Only active x coordinates receive the meet saving. -/
def priorCredit (l : ℕ) (c : Alphabet d) : ℝ :=
  Sum.elim (Sum.elim (fun i : ↥d.positiveMass =>
    R (counts d.marked i.val) * ((l:ℝ) * Real.log p.val)) (fun _ => 0))
    (fun _ => 0) c

theorem priorCredit_sum (l : ℕ) :
    (∑ c : Alphabet d, priorCredit d p l c) =
      rTotal d * ((l:ℝ) * Real.log p.val) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [priorCredit, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero,
    rTotal, Finset.sum_mul]

theorem priorSum (a : Plan d G) (l : ℕ) (K : ℝ) :
    (∑ _α : Fin a.A, ∑ _k : Fin (batch G), ∑ c : Alphabet d,
      (K - a.out.mass * priorCredit d p l c)) =
      (a.A:ℝ) * (batch G:ℝ) * (Fintype.card (Alphabet d) * K -
        a.out.mass * (rTotal d * ((l:ℝ) * Real.log p.val))) := by
  have single : (∑ c : Alphabet d, (K - a.out.mass * priorCredit d p l c)) =
      Fintype.card (Alphabet d) * K - a.out.mass * (rTotal d * ((l:ℝ) * Real.log p.val)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, priorCredit_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  simp only [single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]

end
end Erdos366.Skeleton.Neutral
open Erdos366.Skeleton.Neutral
#print axioms priorCredit
#print axioms priorCredit_sum
#print axioms priorSum
