import SK161TagsBase
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Uniform bounds survive averaging over the stage-dependent batch index. -/
theorem oldBatchMean {A : ℕ} (hA : 0 < A) (f : Fin A → ℝ) (B : ℝ)
    (h : ∀ a, 0 ≤ f a ∧ f a ≤ B) :
    0 ≤ (∑ a, f a) / A ∧ (∑ a, f a) / A ≤ B := by
  have ha : 0 < (A : ℝ) := by exact_mod_cast hA
  refine ⟨div_nonneg (sum_nonneg fun a _ => (h a).1) ha.le, ?_⟩
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun a _ => (h a).2) ha.le).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ ha.ne']

omit [IsGalois ℚ E] in
theorem oldCount_bound (p : Plan d G) (l : L) {C : ℝ} {k : ℕ} (ho : oldBands d p C k) :
    0 ≤ oldCount d p l ∧ oldCount d p l ≤ C * G := by
  unfold oldCount
  refine oldBatchMean p.many _ _ fun a => ⟨sum_nonneg fun z _ => by split <;> norm_num, ?_⟩
  calc
    _ ≤ ∑ _z ∈ p.old a, (1 : ℝ) := by
      exact sum_le_sum fun z _ => by split <;> norm_num
    _ = ((p.old a).card : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ C * G := by
      refine le_trans ?_ ho.1
      exact Nat.cast_le.mpr (card_le_card fun z hz => mem_biUnion.mpr ⟨a,mem_univ _,hz⟩)

omit [IsGalois ℚ E] in
/-- One absolute error of size G⁻⁴ per old marker is negligible even before
using any cancellation between batches or labels. -/
theorem oldCount_tiny (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) (l : L) :
    Tendsto (fun G => oldCount d (q G) l * tiny 4 G) atTop (𝓝 0) := by
  obtain ⟨C,k,_,ho⟩ := hg.1
  have ht : Tendsto (fun G : ℕ => (G : ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hz := (tendsto_const_nhds (x := C)).mul ht.inv_tendsto_atTop
  simp only [mul_zero, Pi.inv_apply] at hz
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards [ho] with G hG
    exact mul_nonneg (oldCount_bound d _ l hG.2.1).1 (by unfold tiny; positivity)
  · filter_upwards [ho, eventually_gt_atTop 0] with G hG hp
    have hpos : 0 < (G : ℝ) := by exact_mod_cast hp
    refine (mul_le_mul_of_nonneg_right (oldCount_bound d _ l hG.2.1).2
      (by unfold tiny; positivity : 0 ≤ tiny 4 G)).trans ?_
    unfold tiny
    apply le_of_eq
    field_simp

omit [IsGalois ℚ E] in
/-- The nominal log-length mean has polynomial growth. Its product with
the error in the tag normalization still tends to zero. -/
theorem oldTagLength (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) (l : L) :
    Tendsto (fun G => (((q G).tag l).mass / (q G).out.mass - 1) * ellMean d (q G) l)
      atTop (𝓝 0) := by
  obtain ⟨C,k,hC,ho⟩ := hg.1
  have hr : feeRapid (fun G => ((q G).tag l).mass / (q G).out.mass) 1 :=
    fun j => (hg.2.2 j).mono fun _ hj => (hj l).1
  refine feeRapid_mul (m := fun G => ellMean d (q G) l) hr ⟨C^2,k+1,?_⟩
  filter_upwards [ho,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop 1)] with G hG h1
  have h : 0 ≤ ellMean d (q G) l ∧ ellMean d (q G) l ≤ C^2 * (G:ℝ)^(k+1) :=
    oldBatchMean (q G).many _ _ fun a => feeLength d (q G) a l hC hG.2.1 h1
  rw [abs_of_nonneg h.1]
  exact h.2

omit [IsGalois ℚ E] in
/-- Tag normalization and the per-marker G⁻⁴ loss disappear jointly.
There is no boundedness or convergence assumption on the mean log length.
The comparison accepts a nonnegative coefficient to match the application,
although the convergence argument works for arbitrary fixed real r. -/
theorem oldTagLimit (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) (l : L) (r : ℝ)
    (_hr : 0 ≤ r) :
    smallLE (fun G => r * ellMean d (q G) l / ((Module.finrank ℚ E : ℝ) * share d l))
      (fun G => (((q G).tag l).mass / (q G).out.mass / share d l) * r *
        (ellMean d (q G) l / (Module.finrank ℚ E : ℝ) - oldCount d (q G) l * tiny 4 G)) := by
  have hratio : feeRapid (fun G => ((q G).tag l).mass / (q G).out.mass) 1 :=
    fun j => (hg.2.2 j).mono fun _ hj => (hj l).1
  have hlim := ((oldTagLength d q hg l).mul
      (tendsto_const_nhds (x := -r / ((Module.finrank ℚ E : ℝ) * share d l)))).add
    (((feeRapid_limit hratio).mul (oldCount_tiny d q hg l)).mul
      (tendsto_const_nhds (x := r / share d l)))
  simp only [zero_mul,mul_zero,add_zero] at hlim
  intro ε he
  filter_upwards [hlim.eventually (gt_mem_nhds he)] with G hG
  apply sub_le_iff_le_add'.mp
  refine le_trans (le_of_eq ?_) hG.le
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldBatchMean
#print axioms Erdos366.Skeleton.Neutral.oldCount_bound
#print axioms Erdos366.Skeleton.Neutral.oldCount_tiny
#print axioms Erdos366.Skeleton.Neutral.oldTagLength
#print axioms Erdos366.Skeleton.Neutral.oldTagLimit
