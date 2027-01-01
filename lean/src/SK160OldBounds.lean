import SK159End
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

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/-- Uniform bound for the paper's mode M whenever log s ≥ 1/C. -/
def oldPsiBound (C : ℝ) : ℝ :=
  (C + 1) * (1 + |Real.eulerMascheroniConstant| + C) + 1

theorem oldPsi_le {s C : ℝ} (hC : 0 < C) (hs : 0 < s) (h : 1 / C ≤ Real.log s) :
    modePsi s ≤ oldPsiBound C := by
  have hgap : 1 / C ≤ s-1 := h.trans (Real.log_le_sub_one_of_pos hs)
  have hd : 0 < s-1 := lt_of_lt_of_le (by positivity) hgap
  have hlin : s ≤ (C+1)*(s-1) := by
    have he := (div_le_iff₀ hC).mp hgap
    linarith
  have hlog : Real.log (s/(s-1)) ≤ C := by
    apply (Real.log_le_sub_one_of_pos (div_pos hs hd)).trans
    linarith only [(div_le_iff₀ hd).mpr hlin]
  have hmain : s * (1 - Real.eulerMascheroniConstant + Real.log (s/(s-1))) ≤
      (C+1)*(s-1) * (1 + |Real.eulerMascheroniConstant| + C) :=
    mul_le_mul_of_nonneg_left
      (by linarith only [hlog,neg_le_abs Real.eulerMascheroniConstant]) hs.le |>.trans
      (mul_le_mul_of_nonneg_right hlin (by positivity))
  unfold modePsi oldPsiBound
  rw [div_le_iff₀ (by positivity : 0 < 2*(s-1))]
  have hpos : 0 ≤ (C+1) * (s-1) * (1+|Real.eulerMascheroniConstant|+C) := by positivity
  linarith only [hmain, Real.log_le_sub_one_of_pos hd, hpos, hd]

/-- A uniform height bound on all assignments gives the same log size,
up to one, for the square-mean part of the marker price. -/
theorem oldSquareLog {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℂ)
    {H : ℝ} (hH : 0 ≤ H) (hf : ∀ i, ‖f i‖ ≤ Real.exp H) :
    Real.log (Real.sqrt (1 + (∑ i, ‖f i‖^2) / Fintype.card ι)) ≤ H + 1 := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ i, ‖f i‖^2) / Fintype.card ι ≤ Real.exp H ^ 2 := by
    rw [div_le_iff₀ hc]
    calc
      _ ≤ ∑ _ : ι, Real.exp H ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀
        (norm_nonneg _) (hf i) _
      _ = _ := by simp [mul_comm]
  have h1 : 1 ≤ Real.exp H := Real.one_le_exp hH
  have hr : Real.sqrt (1 + (∑ i, ‖f i‖^2) / Fintype.card ι) ≤ Real.exp H * 2 := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [sq_nonneg (Real.exp H - 1)]
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  exact hr.trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos H).le)

/-- Bounds for an enlarged old band. They are uniform in the leaf and
independent of the upper end of the band. -/
theorem oldBandBounds (p : Plan d G) {C : ℝ} (hC : 0 < C) (l : L) (I : Band)
    (hlo : p.κ₀ * Real.exp G < share d l * I.lo) (hsize : 1/C ≤ logSize I) :
    let J := expanded d l I 1 one_pos G
    p.κ₀ * (1/J.lo - 1/J.hi) ≤ Real.exp 1 * Real.exp (-(G:ℝ)) ∧
    modePsi (J.hi / J.lo) ≤ oldPsiBound C := by
  let δ := Real.exp (-(Real.log G)^2)
  let J := expanded d l I 1 one_pos G
  have hδ : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hp := p.pos
  have hj := J.pos
  have hk := hj.trans J.lt
  constructor
  · change p.κ₀ * (1/J.lo - 1/J.hi) ≤ _
    calc
      _ ≤ p.κ₀ * (1/J.lo) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp.le
      _ ≤ Real.exp δ * Real.exp (-(G:ℝ)) := by
        rw [← mul_div_assoc, mul_one, div_le_iff₀ hj]
        change _ ≤ _ * (share d l * 1 * I.lo * Real.exp (-δ))
        rw [mul_one, Real.exp_neg, Real.exp_neg]
        field_simp
        exact hlo.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδ) (Real.exp_pos _).le
  · apply oldPsi_le hC (div_pos hk hj)
    apply hsize.trans
    have hI := I.pos
    have hL : 0 < share d l := by unfold share; positivity
    apply Real.log_le_log (div_pos (hI.trans I.lt) hI)
    rw [div_le_div_iff₀ hI hj]
    change I.hi * (share d l * 1 * I.lo * Real.exp (-δ)) ≤
      share d l * 1 * I.hi * Real.exp δ * I.lo
    have hle := Real.exp_le_exp.mpr (neg_le_self (Real.exp_pos (-(Real.log G)^2)).le)
    have hU := hI.trans I.lt
    exact (show _ = I.hi * (share d l * 1 * I.lo) * Real.exp (-δ) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by unfold δ; ring))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldPsiBound
#print axioms Erdos366.Skeleton.Neutral.oldPsi_le
#print axioms Erdos366.Skeleton.Neutral.oldSquareLog
#print axioms Erdos366.Skeleton.Neutral.oldBandBounds
