import SK249OffMean
import SK249OffTarget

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

/-- A scalar with poles allowed only away from the candidate line
bounds the actual matching allowance. This uses no disjointness of
the successful bands for different directions. -/
theorem mask249 (g : Gal(E/ℚ)) (hn : 0 < n) (he : Even n)
    (hx : Nonrational x y) (hD : partition d D) (hT : Wdata x y T)
    {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, element249 D (off249 x y D g) (ε/16) ρ j →
      matching223 x y (g x) (g y) D (ρ^j) ρ ≤ ρ^j*(2/3 + flagMass T/2 + ε/8) := by
  have ht := offTarget249 d D g hn he hx hD
  filter_upwards [upper223 d D hn he hD hr (show 0 < ε/16 by positivity)] with j hj
  rintro ⟨a,ha,hf,harch⟩
  have hs := pow_pos (zero_lt_one.trans hr) j
  have hh := global248 _ (offMean249 (x:=x) (y:=y) D g hs hr) a ha hf harch
  have hw := mul_nonneg hs.le (flagMass_nonneg hT)
  linarith only [hh,hj,hw,mul_le_mul_of_nonneg_left ht hs.le]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mask249
