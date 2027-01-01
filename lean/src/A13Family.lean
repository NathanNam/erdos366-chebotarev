import A13Weights
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}

/-- One simultaneous outcome for the entire number field. -/
abbrev Family (H : ColdPrice A) (i : K →+* A) (t : ℝ) :=
  ∀ w : FinPlace K, H.Sample i t w

abbrev Demand (K : Type) [Field K] [NumberField K] := Finset (FinPlace K) × Test K

def part (P : Family H i t) (T : Test K) (w : FinPlace K) : ℝ :=
  w.place.weight * loss T (P w)

def bill (P : Family H i t) (d : Demand K) : ℝ :=
  (∑ w ∈ d.1, part P d.2 w) - t * Price.arch d.2.entries

theorem part_nn (P : Family H i t) (T : Test K) (w : FinPlace K) : 0 ≤ part P T w :=
  mul_nonneg w.place.weight_pos.le (loss_nn T (P w))

theorem extend_bundle (hf : H.ProductFormulaAt i) (ht : 0 < t) (Q : Bundle H i t s) :
    ∃ P : Family H i t, ∀ d : Demand K, d.1 ⊆ s → bill P d ≤ excess d.2 Q := by
  let P : Family H i t := fun w =>
    if h : w ∈ s then Q ⟨w,h⟩ else Classical.choice (hf.sample_nonempty ht w)
  have he (T : Test K) : (∑ w ∈ s, part P T w) = cost T Q := by
    rw [← Finset.sum_attach]
    change (∑ w : s, part P T w.val) = cost T Q
    exact Finset.sum_congr rfl fun w _ => by simp only [part, P, dite_eq_left w.property]
  refine ⟨P,fun d hd => ?_⟩
  unfold bill excess
  refine sub_le_sub ?_ le_rfl
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hd (fun w _ _ => part_nn P d.2 w)

theorem weighted_family [Fintype I] (hf : H.ProductFormulaAt i) (ht : 0 < t)
    (d : I → Demand K) (n : I → ℕ) :
    ∃ P : Family H i t, ∑ j, (n j : ℝ) * bill P (d j) ≤ 0 := by
  let u := Finset.univ.biUnion (fun j => (d j).1)
  obtain ⟨Q,hQ⟩ := weighted_tests hf ht u (fun j => (d j).2) n
  obtain ⟨P,hP⟩ := extend_bundle hf ht Q
  refine ⟨P, (Finset.sum_le_sum ?_).trans hQ⟩
  intro j hj
  exact mul_le_mul_of_nonneg_left (hP (d j)
    (fun w hw => Finset.mem_biUnion.mpr ⟨j,hj,hw⟩)) (Nat.cast_nonneg _)

end
end Erdos366.Prices.Laws
