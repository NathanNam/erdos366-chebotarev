import SK141Joint
import BH79Finish
import BI78Finish
import BL78Finish
import BM78System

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


open Erdos366.SiteGate Erdos366.FreshGate Erdos366.JointGate Erdos366.SupplyGate

omit [IsGalois ℚ E] in
theorem signed1523 (sys : WindowPrice.System E) (σ : Shape)
    {a : ℝ} (hs : 0 < offset a ∧ offset a ≤ threshold (levels σ))
    {v : FinPlace E} (Z : ScaledModel v 0) (hz : Z.testPrice.SameTaps sys.C) :
    let J := strip 0 ((offset a)^2/2) (by unfold offset; positivity)
    FieldLists Z.series σ (offset a) J ∧ Signed Z.series σ (offset a) J := by
  intro J
  have hc : 0 < Erdos366.SiteGate.constant (reach (levels σ)) (levels σ) := by
    unfold Erdos366.SiteGate.constant Erdos366.SiteGate.coefficient
    positivity
  have h := Z.tendsto_b.comp Z.tendsto_fst
  have localBound : ∀ n : ℕ, 0 < n → 2^levels σ ∣ n → Convolution Z.series σ (offset a) J n :=
    fun _ kn hn => Erdos366.SiteGate.at_zero sys Z hz σ hs.1 hs.2 kn hn
  have joint := Erdos366.VectorGate.of_local hc.le localBound
  refine ⟨Erdos366.JointGate.field_lists h joint,?_⟩
  intro V _ F _ _ n β _ tag d s a₀ N ι _ A _ g₀ out φ code pad hn c hc' q
  exact Erdos366.SupplyGate.secant h a₀ hs.1 hs.2 rfl code pad hn hc' q

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signed1523
