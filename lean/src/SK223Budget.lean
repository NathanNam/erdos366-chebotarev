import SK223Slope
import SK223Finite
import SK223Upper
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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

theorem budget223 (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hst : Global366.GainLink.SlotStable x y T) (hD : partition d D)
    {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ z : Row E, z ≠ 0 →
      (∀ v, (boxes221 d T D σ (ρ^j) ρ v).Contains v z) →
      (∀ g : Gal(E/ℚ), z 0 * g y = z 1 * g x →
        matching223 x y (g x) (g y) D (ρ^j) ρ ≤ ρ^j*(2/3 + flagMass T/2 + ε/8)) →
      lineBudget183 (forms223 x y T) z
        ((flagMass T/2+2) * ρ^j - ρ^j * (-(2:ℝ)/3-ε/2)) (ρ^j*(2/3+ε/8)) := by
  filter_upwards [finite223 d T D σ hT hr,upper223 d D hn he hD hr (show 0 < ε/8 by positivity)]
    with j hf hu
  intro z hz h hm
  have hs := pow_pos (zero_lt_one.trans hr) j
  have hw := flagMean221 T hT
  have hh := lineFlagMean223 (z 0) (z 1) T hT
  have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! heq
    apply hz
    funext i
    fin_cases i
    · exact heq.1
    exact heq.2
  refine ⟨⟨_,_,(HasMean.const_mul (ρ^j / 2) hw).add
    (constMean200 E D (order221 D) hs hr),?_,?_,fun v => (hf z hz v (h v)).1⟩,
    ⟨_,_,((HasMean.const_mul (-(ρ^j)/2) hw).add (HasMean.const_mul (ρ^j) hh)).add
      (partMean223 x y (z 0) (z 1) D (ρ^j) ρ),?_,?_,fun v => (hf z hz v (h v)).2⟩⟩
  · linarith only [hu,hs,mul_pos hs hε]
  · intro v
    simp [chargeFlag221,scalarCost183]
  · exact slope223 T D hx hst hs hε (z 0) (z 1) hne hm
  · intro v
    simp [chargeFlag221,lineFlag223,part223]

omit [IsGalois ℚ E] in
theorem ample223 (hn : 0 < n) (he : Even n) (hD : partition d D)
    (hW : 4/3 ≤ flagMass T) {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ g : Gal(E/ℚ),
      matching223 x y (g x) (g y) D (ρ^j) ρ ≤ ρ^j*(2/3 + flagMass T/2 + ε/8) := by
  filter_upwards [upper223 d D hn he hD hr (show 0 < ε/8 by positivity)] with j hu
  intro g
  have hs := pow_pos (zero_lt_one.trans hr) j
  exact (matchingLe223 x y (g x) (g y) D hs hr).trans
    (hu.trans (mul_le_mul_of_nonneg_left (by linarith only [hW]) hs.le))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.budget223
#print axioms Erdos366.Skeleton.Neutral.ample223
