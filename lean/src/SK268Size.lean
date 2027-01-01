import SK268Cover
import SK268Weight
import SK268Nominal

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


open WindowPrice
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
omit [IsGalois ℚ E]
set_option maxHeartbeats 9000000

variable (A : L → Finset (Fin (batch G) → 𝓞 E))
    (D₀ ρ ε : ℝ)

theorem vectorWidth268
    (hw : 0 ≤ residual267 d p a c D₀) (he : 0 ≤ ε)
    (hm : ∀ i, (p.tag i).mass / p.out.mass ≤ 1 + ρ)
    (hc : ∀ i z, leafVector267 d p a c i z ∈ A i)
    (ha : ∀ i, Real.log (A i).card / (batch G:ℝ) ≤
      Module.finrank ℚ E * share d i * residual267 d p a c D₀ + both268 d p a c i + ε) :
    vectorCost267 d p a c ≤ (batch G:ℝ) * (allLength267 d p a c +
      p.out.mass * (Module.finrank ℚ E * residual267 d p a c D₀ +
        (ρ * Module.finrank ℚ E * residual267 d p a c D₀ + (1+ρ) * Fintype.card L * ε))) := by
  exact weight268 (fun i => (p.tag i).mass) (share d) (both268 d p a c)
    (fun i => Real.log (Set.range (leafVector267 d p a c i)).ncard)
    (batch_pos G) p.out.mass_pos (Nat.cast_nonneg _) hw he
    (fun i => (p.tag i).mass_pos.le) (fun i => by unfold share; positivity)
    d.kraft hm (nominalLe268 d p a c)
    (fun i => (cover268 d p a c i (A i) (hc i)).trans (ha i))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vectorWidth268
