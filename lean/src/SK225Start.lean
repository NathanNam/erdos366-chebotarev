import SK223Budget
import SK183MinHeight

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


open OAI.NumberTheory.Beal.NeutralSubstitution
open Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- At the start of a run, charge every available pole in full. No
restriction on the direction or its matching places is necessary. -/
theorem start225 (hn : 0 < n) (he : Even n) (hT : Wdata x y T) (hD : partition d D)
    {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      bad183 (boxes221 d T D σ (ρ^j) ρ) (ρ^j * (-(2:ℝ)/3+ε)) (ρ^j * (-(2:ℝ)/3-ε/2)) →
      lineHeight183 (line183 (boxes221 d T D σ (ρ^j) ρ) (ρ^j * (-(2:ℝ)/3+ε))) ≤
        (flagMass T/2+2)*ρ^j := by
  filter_upwards [finite223 d T D σ hT hr, upper223 d D hn he hD hr (show (0:ℝ) < 1 by norm_num)]
    with j hf hu
  rintro ⟨z,hz,ht,heq⟩
  have hs := pow_pos (zero_lt_one.trans hr) j
  have hm := (HasMean.const_mul (ρ^j / 2) (flagMean221 T hT)).add
    (constMean200 E D (order221 D) hs hr)
  rw [lineHeightEq183 hz heq]
  refine le_trans ((good_sup.hasMean_height z).le
    (hm.add (hasMean_arch (ρ^j * (-(2:ℝ)/3-ε/2)))) ?_) ?_
  · rintro (v|v)
    · rw [arch_eq (by simp)]
      exact (rowInf183 hz ht v).trans (le_add_of_nonneg_left
        (by simp [chargeFlag221,scalarCost183]))
    · rw [arch_eq_zero (by simp),add_zero]
      exact (hf z hz v (ht.1 v)).1
  · linarith only [hu,hs,mul_pos hs hε]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.start225
