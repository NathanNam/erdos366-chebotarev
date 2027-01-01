import SK249Mask
import SK240End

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


/-- A large matched charge forces a stabilizer-fixed direction and
rules out even one complementary element at the indicated tolerance. -/
theorem pressure278 (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hD : partition d D) {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ g : Gal(E/ℚ),
      ρ^j*(2/3 + flagMass T/2 + ε/8) < matching223 x y (g x) (g y) D (ρ^j) ρ →
      (∀ r : Gal(E/ℚ), r (x/y) = x/y → r (g (x/y)) = g (x/y)) ∧
      ¬element249 D (off249 x y D g) (ε/16) ρ j := by
  refine eventually_all.mpr fun g => ?_
  by_cases hf : ∀ r : Gal(E/ℚ), r (x/y) = x/y → r (g (x/y)) = g (x/y)
  · filter_upwards [mask249 d T D g hn he hx hD hT hr hε] with j hj
    exact fun h => ⟨hf,fun e => h.not_ge (hj e)⟩
  push Not at hf
  obtain ⟨r,hfix,hmove⟩ := hf
  filter_upwards [half240 D hx.1 hfix hmove hr,
    upper223 d D hn he hD hr (show 0 < ε/4 by positivity)] with j hj hu
  intro h
  have hw := mul_nonneg (pow_nonneg (zero_lt_one.trans hr).le j) (flagMass_nonneg hT)
  exfalso
  linarith only [hj.trans hu, hw, h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pressure278
