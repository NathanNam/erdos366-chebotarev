import SK915End
import SK914End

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


open Matrix Finset Real Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I D : Type} [Fintype D] [DecidableEq D]
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000


theorem amount916 {p q : ℝ} (h : q < p) :
    (head758 p - head758 q) - (p * log √(p-q) + q * log (√(p-q))⁻¹) + (p-q)/2 =
      zeroCost914 p q := by
  rw [log_inv,log_sqrt (sub_pos.mpr h).le]
  unfold head758 zeroCost914
  ring

theorem zero916 {X : Type} [Fintype X] (e : D → I) (l g p q : D → ℝ)
    (hi : Function.Injective g) (h : ∀ i, q i < p i) :
    ∃ w : Link I D, w.e = e ∧ w.l = g ∧
      (∀ i, 0 < (w.L i i).re ∧ ((w.L i i).re : ℂ) = w.L i i) ∧
      (∀ i, 0 < (w.U i i).re ∧ ((w.U i i).re : ℂ) = w.U i i) ∧
      (∀ t j, w.L t j ≠ 0 → l j ≤ l t) ∧
      tax807 p q w + charge746 w (fun _ : X => 0) =
        ∑ i, zeroCost914 (p i) (q i) := by
  obtain ⟨w,we,wg,wL,wU,wG,wK⟩ :=
    diagonal915 e g (fun i => p i-q i) hi (fun i => sub_pos.mpr (h i))
  have h₁ (i : D) : 0 < Real.sqrt (p i - q i) := Real.sqrt_pos.mpr (sub_pos.mpr (h i))
  refine ⟨w,we,wg,?_,?_,?_,?_⟩
  · intro i
    rw [wL,diagonal_apply_eq]
    exact ⟨h₁ i,rfl⟩
  · intro i
    rw [wU,diagonal_apply_eq,← Complex.ofReal_inv]
    exact ⟨inv_pos.mpr (h₁ i),rfl⟩
  · intro i j he
    by_cases h₀ : i = j
    · exact (congrArg l h₀).ge
    rw [wL,diagonal_apply_ne _ h₀] at he
    exact (he rfl).elim
  have hc : charge746 w (fun _ : X => 0) = (∑ i, (p i-q i))/2 := by
    simp [charge746,rmean,wG,wK,trace_diagonal,Complex.re_sum]
  rw [tax807,hc,wL,wU]
  simp only [diagonal_apply_eq,← Complex.ofReal_inv,Complex.ofReal_re]
  simp only [sum_div,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => amount916 (h i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.amount916
#print axioms Erdos366.Skeleton.Neutral.zero916
