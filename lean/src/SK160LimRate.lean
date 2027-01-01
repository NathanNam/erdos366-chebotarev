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

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Rates needed when the coefficient error multiplies an increasing log size. -/
def feeRapid (v : ℕ → ℝ) (V : ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ G : ℕ in atTop, |v G - V| ≤ tiny k G

theorem feeTinyOne : Tendsto (tiny 1) atTop (𝓝 0) := by
  change Tendsto (fun G : ℕ => 1 / (G:ℝ)^1) atTop (𝓝 0)
  simpa only [pow_one] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem feeRapid_limit {v : ℕ → ℝ} {V : ℝ} (h : feeRapid v V) :
    Tendsto v atTop (𝓝 V) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h 1, feeTinyOne.eventually (gt_mem_nhds hε)] with G hG hsmall
  rw [Real.dist_eq]
  exact hG.trans_lt hsmall

theorem feeRapid_mul {v m : ℕ → ℝ} {V : ℝ} (h : feeRapid v V)
    (hb : ∃ (C : ℝ) (k : ℕ), ∀ᶠ G : ℕ in atTop, |m G| ≤ C * (G:ℝ)^k) :
    Tendsto (fun G => (v G - V) * m G) atTop (𝓝 0) := by
  obtain ⟨C,k,hb⟩ := hb
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (show Tendsto (fun G => C * tiny 1 G) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := C)).mul feeTinyOne)
  filter_upwards [h (k+1), hb, eventually_gt_atTop 0] with G hG hB hp
  have hpos : 0 < (G:ℝ) := by exact_mod_cast hp
  simp only [Function.comp_apply,abs_mul]
  calc
    _ ≤ tiny (k+1) G * (C * (G:ℝ)^k) :=
      mul_le_mul hG hB (abs_nonneg _) (by unfold tiny; positivity)
    _ = C * tiny 1 G := by
      simp only [tiny,pow_succ]
      field_simp

/-- A common small mass error and a small width coefficient error can be
absorbed even before the limit of the log size is subtracted. -/
theorem feeCombine (p R a L m : ℕ → ℝ) (r x : ℝ)
    (hp : feeRapid p 1) (hR : feeRapid R r)
    (ha : Tendsto a atTop (𝓝 x)) (hL : Tendsto (fun G => L G - m G) atTop (𝓝 0))
    (hb : ∃ (C : ℝ) (k : ℕ), ∀ᶠ G : ℕ in atTop, |m G| ≤ C * (G:ℝ)^k) :
    Tendsto (fun G => p G * (a G + R G * L G) - (x + r * m G)) atTop (𝓝 0) := by
  have hw := feeRapid_limit hp
  have hv := feeRapid_limit hR
  have he := (((hw.mul ha).sub (tendsto_const_nhds (x := x))).add
    ((hw.mul hv).mul hL)).add ((feeRapid_mul hp hb).mul hv) |>.add (feeRapid_mul hR hb)
  simp only [one_mul,sub_self,mul_zero,zero_mul,add_zero] at he
  refine he.congr' (Eventually.of_forall fun G => ?_)
  dsimp only
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feeRapid
#print axioms Erdos366.Skeleton.Neutral.feeTinyOne
#print axioms Erdos366.Skeleton.Neutral.feeRapid_limit
#print axioms Erdos366.Skeleton.Neutral.feeRapid_mul
#print axioms Erdos366.Skeleton.Neutral.feeCombine
