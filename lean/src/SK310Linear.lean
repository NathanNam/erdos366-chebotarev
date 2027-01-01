import SK305End
import EnergyExample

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


open Global366.SymStep Global366.GainLink.Packet
open scoped BigOperators
variable (f : S → Profile (Aut E))

/-- The symmetric matrix and an identity matrix on all new scalar ports. -/
def matrix310 (S : Type) (n : ℕ) (x y c b : E) (g : Aut E) :
    Coord n S → Coord n S → E :=
  Sum.elim (fun i => Sum.elim (fun j => Diagonal.row n x y c b g i (.inl j)) (fun _ => 0))
    (fun s => Sum.elim (fun _ => 0) (fun t => if s = t then 1 else 0))

omit [IsGalois ℚ E] in
theorem independent310 {c b : E} (hdet : x*b-y*c = 1) (g : Aut E) :
    LinearIndependent E (matrix310 S n x y c b g) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have hleft : ∀ i, a (.inl i) = 0 := by
    apply Fintype.linearIndependent_iff.mp (Diagonal.row_independent hdet g n)
      (fun i => a (.inl i))
    funext j
    cases j with
    | inr e => exact isEmptyElim e
    | inl j =>
      have he := congrFun ha (.inl j)
      simpa only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply,matrix310,Sum.elim_inl,Sum.elim_inr,mul_zero,Finset.sum_const_zero,
        add_zero] using he
  rintro (i | s)
  · exact hleft i
  have he := congrFun ha (.inr s)
  simp [Fintype.sum_sum_type,Finset.sum_apply,matrix310] at he
  exact he

omit [IsGalois ℚ E] [Fintype S] in
theorem separate310 {c b : E} (g : Aut E) (i j : Coord n S)
    (h : block i ≠ block j) : matrix310 S n x y c b g i j = 0 := by
  cases i <;> cases j <;> simp_all [matrix310,SlotEnergy.block]

abbrev letters310 (E : Type) [Field E] [NumberField E] (S : Type) (n : ℕ) :=
  Aut E × Coord n S


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.matrix310
#print axioms Erdos366.Skeleton.Neutral.independent310
#print axioms Erdos366.Skeleton.Neutral.separate310
#print axioms Erdos366.Skeleton.Neutral.letters310
