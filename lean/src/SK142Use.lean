import SK142Calls

/-! Consumer check only. It does not prove calibration, the two source
inequalities, eventual preparation of the packets or Theorem D. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

def samePlan (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G) : Prop :=
  ∀ᶠ G : ℕ in atTop, ready d U (q G) →
    (prefixMean G (fun l => total d b t U (q G) l sys) ≤
      prefixMean G (fun l => allowance d b t U (q G) l sys)) ∧
    ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
      total d b t U (q G) l sys ≤ allowance d b t U (q G) l sys ∧
      atLarge d b t U (q G) l sys ∧ atSmall d b t U (q G) l sys

theorem simultaneous (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
    (h : neutralAt d b t U sys q) (r : bothDepths d b t U sys q) :
    samePlan d b t U sys q := by
  filter_upwards [h,r] with G hg hr
  intro hready
  refine ⟨?_,fun l hl hu => ⟨hg hready l hl hu,hr hready l hl hu⟩⟩
  unfold prefixMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  exact hg hready _ (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)

/-- The thresholds in the input drafts may differ. We intersect
the eventual conditions before selecting the calibrated sequence. -/
theorem consumer (hc : calibration74) (hn : neutral88) (hr : calls89) :
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → ∀ b : Stage d, inputs d b →
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∃ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
      calibrated d b U sys q ∧ samePlan d b t U sys q := by
  intro E _ _ _ hi x y hxy n hn0 he P S L _ _ _ d hd b hb
  have a := hn E hi x y hxy n hn0 he P S L d hd b hb
  have r := hr E hi x y hxy n hn0 he P S L d hd b hb
  filter_upwards [a,r] with D h1 h2
  intro t ht
  filter_upwards [h1 t ht,h2 t ht] with U h3 h4
  intro hu
  obtain ⟨sys,hp,q,hcommon,htests⟩ :=
    hc E hi x y hxy n hn0 he P S L d hd b.rows hb.2.2.2.1.2.2
      b.xOrd b.yOrd b.pr U hu.1
  have hcal : calibrated d b U sys q := ⟨hp,hcommon,htests⟩
  exact ⟨sys,q,hcal,simultaneous d b t U sys q (h3 hu sys q hcal) (h4 hu sys q hcal)⟩

end
end Erdos366.Skeleton.Neutral
