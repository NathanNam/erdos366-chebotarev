import CV11Mean
import CV11Reduce
import CV11Pool
import OAI.NumberTheory.Beal.Gauss.Zoom
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

namespace Erdos366.PacketCosts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6300000
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {E : Type} [Field E] [NumberField E]

/-- Retain the prices, place and taps of this very frame.
Adapted from the assembly in WindowPrice/Frame.lean. -/
theorem retain (F : WindowPrice.Frame E)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
      (t : Test E A), F.OK t) :
    ∃ S : WindowPrice.System E, S.C = F.C ∧ S.W = F.W ∧ S.v₀ = F.v₀ ∧
      ∀ i, (F.lab i).testPrice.SameTaps S.C := by
  refine ⟨{ C := F.C
            W := F.W
            v₀ := F.v₀
            C_transfer' := F.ice.reindex (fun i => ⟨F.lab i, fun ht => (h _).same i ht⟩) (fun _ => rfl)
            W_transfer := F.warm
            C_scale := fun hg t => (h t).hom hg
            dom := fun v _ hk _ ht => (h _).dom v hk ht
            pf := fun hk _ _ ht => (h _).pf hk ht }, rfl, rfl, rfl, ?_⟩
  exact fun i _ _ _ _ _ ht => (h _).same i ht

/-- A simultaneous dilation realization, for any supplied protocol.
The laboratory and system do not depend on the subsequent packets. -/
theorem from_sheet [Profiles] {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : E →+* F} {U : Gauss.System e} (Z : Gauss.Zoom U)
    (v : FinPlace E) (h : Z.WindowProtocol) :
    ∃ S : WindowPrice.System E, Represents S (Z.coldLab v) ∧
      S.W = (realFrame Z v).W ∧ S.v₀ = v ∧
      ∀ g : Factor, (Pool.frozen Z v g).testPrice.SameTaps S.C := by
  obtain ⟨S,hc,hw,hv,ht⟩ := retain (realFrame Z v)
    (reduce_frame _ fun _ => literal Z v h)
  refine ⟨S,?_,hw,hv,ht⟩
  intro X _ _ A t
  rw [hc]
  rfl

/-- Construct a system and the actual zero-scale laboratories giving its prices.
Uses the inputs of WindowPrice/Existence.lean while keeping the witness. -/
theorem live (E : Type) [Field E] [NumberField E] :
    ∃ (v : FinPlace E) (L : ScaledModel v 0) (S : WindowPrice.System E),
    Represents S L ∧ S.v₀ = v ∧
    ∀ g : Factor, (L.scale g.val g.property).testPrice.SameTaps S.C := by
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  obtain ⟨U, hu⟩ := Gauss.existence (algebraMap E (AlgebraicClosure E))
  obtain ⟨Z⟩ := Gauss.exists_zoom U
  let v : PPlace E 2 := Classical.ofNonempty
  obtain ⟨S,r,_,hv,ht⟩ := from_sheet Z v.val (Z.sheet hu WindowPrice.sensorFormula)
  exact ⟨v.val,Z.coldLab v.val,S,r,hv,ht⟩

end
end Erdos366.PacketCosts
