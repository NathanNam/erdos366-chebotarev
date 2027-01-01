import SK267Sharp
import SK231Psi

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


open WindowPrice
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
omit [IsGalois ℚ E]
set_option maxHeartbeats 9000000

/-- Original, unexpanded log length at the specified leaf. -/
def nominal268 (U : Labels E L) (l : L) : ℝ :=
  ∑ z ∈ U, if z.1 = l then logSize z.2.2 else 0

def both268 (l : L) : ℝ :=
  nominal268 (now d p c) l + nominal268 (p.old a) l

theorem nominalOne268 (s : ℝ) (hs : 0 < s) (U : Labels E L) :
    (∑ l, (p.tag l).mass * nominal268 U l) ≤ length267 d p s hs U := by
  simp only [nominal268,Finset.mul_sum,length267]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [mul_comm,expandedSize231]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (p.tag z.1).mass_pos.le

theorem nominalLe268 :
    (∑ l, (p.tag l).mass * both268 d p a c l) ≤ allLength267 d p a c := by
  simp only [both268,mul_add,Finset.sum_add_distrib,allLength267]
  exact add_le_add (nominalOne268 d p p.κ₀ p.pos (now d p c))
    (nominalOne268 d p 1 one_pos (p.old a))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.nominal268
#print axioms Erdos366.Skeleton.Neutral.both268
#print axioms Erdos366.Skeleton.Neutral.nominalOne268
#print axioms Erdos366.Skeleton.Neutral.nominalLe268
