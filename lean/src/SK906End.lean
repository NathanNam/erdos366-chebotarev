import SK905End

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


open Finset Sensor WindowPrice
variable {D : Type} [Fintype D] (n : ℕ) (I : D → Band) (g : Factor)
set_option maxHeartbeats 5100000
set_option maxRecDepth 24000

theorem copies906 {M : Type} [AddCommMonoid M] (f : Simplex901 D n → D → M) :
    (∑ i : D, ∑ x : Shell901 D n, ∑ t : Fin (x.val i+1), f (along904 i x t) i) =
      ∑ y : Simplex901 D n, ∑ i, f y i := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he := (paths904 (D:=D) i n).symm.sum_comp (fun y => f y i)
  rw [Fintype.sum_sigma] at he
  exact he

theorem live906 (C : D → ℝ) :
    (∑ i : D, ∑ x : Shell901 D n, ∑ t : Fin (x.val i+1),
      (g * scale901 I (along904 i x t).val).val * C i) =
      (∑ y : Simplex901 D n, (g * scale901 I y.val).val) * ∑ i, C i := by
  rw [copies906 n (fun y i => (g * scale901 I y.val).val * C i),sum_mul]
  simp only [mul_sum]

theorem last906 (ω : D → ℝ) :
    (∑ i : D, ∑ x : Shell901 D n, ω i / (slot905 I g x.val i).hi) =
      g.val * ((∑ i : D, ω i / (I i).hi) * shellMass901 I n) := by
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [shellMass901,mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [end905,div_div_eq_mul_div]
  ring

theorem combined906 (C ω : D → ℝ) (c : ℝ) :
    (∑ i : D, ∑ x : Shell901 D n,
      ((∑ t : Fin (x.val i+1), (g * scale901 I (along904 i x t).val).val * C i) +
        c * (ω i / (slot905 I g x.val i).hi))) =
      (∑ y : Simplex901 D n, (g * scale901 I y.val).val) * ∑ i, C i +
        g.val * ((c * ∑ i : D, ω i / (I i).hi) * shellMass901 I n) := by
  simp only [sum_add_distrib,← mul_sum]
  rw [live906,last906]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.copies906
#print axioms Erdos366.Skeleton.Neutral.live906
#print axioms Erdos366.Skeleton.Neutral.last906
#print axioms Erdos366.Skeleton.Neutral.combined906
