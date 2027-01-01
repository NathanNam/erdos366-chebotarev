import SK745End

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


open Matrix Finset Real PowerPrice Erdos366.Noise Sensor WindowPrice
variable {K X J D : Type} [Field K] [Fintype D] [DecidableEq D] {A : Env X} {I : Type} {bs : List (Erdos366.Chain.Link I D)}
    (P : Mux K A J D bs.length) (α : ℝ)
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

theorem positive749 (i : D) : 0 < mass745 P i bs.length :=
  mul_pos (P.weight_pos i) (pow_pos (ratio_pos _) _)

theorem edge749 (i : D) :
    let p := fun k => mass745 P k bs.length
    p i / 2 + P.weight i * lossRate α -
      (P.weight i * center692 P α i + p i * log (tail p i i).re) =
      P.weight i * (log (P.weight i) - eulerMascheroniConstant)/2 +
      p i * (1 - log (p i))/2 + P.weight i * exp (-2*α)/2 := by
  intro p
  rw [lossRate,center692,log_mul (P.weight_pos i).ne' (exp_pos _).ne', log_exp,
    tail,diagonal_apply_eq,Complex.ofReal_re,log_sqrt (positive749 P i).le]
  ring

theorem boundary749 :
    let p := fun k => mass745 P k bs.length
    (∑ i, p i)/2 + (∑ i, P.weight i * lossRate α) -
      ((∑ i, P.weight i * center692 P α i) + ∑ i, p i * log (tail p i i).re) =
      (∑ i, P.weight i * (log (P.weight i) - eulerMascheroniConstant)/2) +
      (∑ i, p i * (1 - log (p i))/2) + (∑ i, P.weight i) * exp (-2*α)/2 := by
  intro p
  rw [Finset.sum_div,Finset.sum_mul,Finset.sum_div]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => edge749 P α i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.positive749
#print axioms Erdos366.Skeleton.Neutral.edge749
#print axioms Erdos366.Skeleton.Neutral.boundary749
