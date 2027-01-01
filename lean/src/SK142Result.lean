import SK142Depth
import SK142Growth
import SK142Separation

/-! Common consumer conclusion for the proposed 7.4, 8.8 and 8.9.
All three named propositions remain explicit premises. -/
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

def combinedAt (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G) : Prop :=
  ∀ᶠ G : ℕ in atTop, ready d U (q G) ∧
    (prefixMean G (fun l => total d b t U (q G) l sys) ≤
      prefixMean G (fun l => allowance d b t U (q G) l sys)) ∧
    ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
      total d b t U (q G) l sys ≤ allowance d b t U (q G) l sys ∧
      atLarge d b t U (q G) l sys ∧ atSmall d b t U (q G) l sys

theorem removeGuard (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
    (c : calibrated d b U sys q) (h : samePlan d b t U sys q) :
    combinedAt d b t U sys q := by
  have hg := c.2.1.1
  filter_upwards [growth d U q hg,separated d q hg,h] with G hG hs he
  have hr : ready d U (q G) := ⟨hG.1,hG.2,hs⟩
  exact ⟨hr,he hr⟩

/-- The lower bounds D₀ and U₀ can be chosen after fixing the stage.
U₀ can be chosen after t, e.g. to meet a separate overlap threshold. -/
theorem shared (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hi : Imaginary E) (hxy : Nonrational x y) (hn0 : 0 < n) (he : Even n)
    (hd : d.Regular) (hb : inputs d b) (D₀ : ℝ) :
    ∃ t : Option S → ℝ, gaps d b D₀ t ∧ ∀ U₀ : ℝ, ∃ U : ℝ,
      U₀ < U ∧ high d b t U ∧
      ∃ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
        calibrated d b U sys q ∧ combinedAt d b t U sys q := by
  have hall := consumer hc hn hr E hi x y hxy n hn0 he P S L d hd b hb
  obtain ⟨D,hD,huse⟩ := ((eventually_gt_atTop D₀).and hall).exists
  obtain ⟨t,ht⟩ := gapChoice d b D
  refine ⟨t,?_,?_⟩
  · intro k z hz
    exact ⟨hD.trans (ht k z hz).1,(ht k z hz).2⟩
  · intro U₀
    obtain ⟨U,hu,hcap,hq⟩ :=
      ((eventually_gt_atTop U₀).and ((capChoice d b t).and (huse t ht))).exists
    obtain ⟨sys,q,hcal,h⟩ := hq hcap
    exact ⟨U,hu,hcap,sys,q,hcal,removeGuard d b t U sys q hcal h⟩

end
end Erdos366.Skeleton.Neutral
