import SK181AuxPaired
import SK181AuxBounds

/- Signed window prices. Adapted from skel176/SK176Joint.lean and SK176Pass.lean.
   All calculations use the original tests and laboratories. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
noncomputable section
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
open WindowPrice
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open WindowPrice
variable {Ω J : Type} [Finite Ω] [Nonempty Ω] [Fintype J] {A : Env Ω}
  (W : J → Win E A) (I : J → Band) (H V : J → ℝ)

omit [IsGalois ℚ E] in
theorem retagCost181 {v : FinPlace E} {k : ℝ} {p : TestPrice E} (hp : p.At v k)
    (B : Test E A) :
    p.cost (B + ∑ j, Test.win (retag181 (W j) (V j)) (I j) (H j)) =
      p.cost (B + ∑ j, Test.win (W j) (I j) (H j)) := by
  apply hp.cost_congr
  intro M
  simp only [Test.read_add, Test.read_sum, Test.read_win]
  rfl

omit [IsGalois ℚ E] in
/-- Use the same sensors at every place. No assumption about marker
pricing, independence or overlap enters this inequality. -/
theorem jointCost181 (sys : WindowPrice.System E) (hs : validPaired sys) {κ : ℝ} (hκ : 0 < κ)
    (B : Test E A) (hb : B.Pure)
    (he : ∀ (j : J) (φ : E →+* ℂ) (u : Ω),
      ‖φ (((W j).x u : E) / ((W j).d : E))‖ ≤ Real.exp (V j))
    (F : Finset (FinPlace E))
    (hc : (B + ∑ j, Test.win (W j) (I j) (H j)).Covered F) :
    let T := B + ∑ j, Test.win (W j) (I j) (H j)
    let T' := B + ∑ j, Test.win (W j) (I j)
      (H j + max (κ * V j / (I j).lo) (κ * V j / (I j).hi))
    ∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
      sys.C.cost T' - sys.C.cost T +
        (κ * B.fee + ∑ j, κ * (W j).cut.I.mass * Real.log 5 / (I j).lo) := by
  have hr : (B + ∑ j, Test.win (retag181 (W j) (V j)) (I j) (H j)).Covered F := by
    simp only [Test.Covered,Test.all_add,Test.all_sum,Test.all_win] at hc ⊢
    exact hc
  have hp := pfSigned181 hs hκ hr
  rw [map_add,map_sum,pureDiscount181 hb,map_add,map_sum,mul_add,Finset.mul_sum,pureFee181 hb] at hp
  simp_rw [fun j => discountRetag181 (W j) (V j) (H j) κ (I j) hκ] at hp
  simp_rw [retagCost181 W I H V sys.C_transfer,
    fun v => retagCost181 W I H V (sys.W_transfer v hκ)] at hp
  dsimp only
  refine hp.trans (add_le_add ?_ (add_le_add le_rfl (Finset.sum_le_sum ?_)))
  · apply le_of_eq
    congr 1
    exact retagCost181 W I _ V sys.C_transfer B
  · exact fun j _ => feeRetag181 (W j) _ _ _ _ hκ (he j)


/-- No sign restriction on the extra windows or their tops. This
suffices for the original grouped law whenever the independent
marker budget fits. -/
theorem independent181 (a : Plan d G) {sys : WindowPrice.System E}
    (hs : validPaired sys)
    (hf : a.κ₀ * (first d a).markers.fee ≤ normalizer (first d a) * archFee d a) :
    groupedAt175 d a sys := by
  let r := first d a
  intro B hB J _ W I H V _ he T T' F hc
  have hb : (B + r.markers).Pure := (Test.all_add _ _ _).mpr ⟨hB.pure,markerPure175 d a⟩
  have h := jointCost181 W I H V sys hs a.pos _ hb he F hc
  rw [map_add, hB.fee, zero_add] at h
  exact h.trans (add_le_add le_rfl (add_le_add hf le_rfl))


theorem unrestrictedSigns181 :
    ∃ sys : WindowPrice.System E, paired sys ∧ validPaired sys ∧
    ∀ (g : ℕ) (a : Plan d g),
      a.κ₀ * (first d a).markers.fee ≤ normalizer (first d a) * archFee d a →
      groupedAt175 d a sys := by
  obtain ⟨sys,hs⟩ := existsValidPaired E
  exact ⟨sys,forgetValid hs,hs,fun _ a hf => independent181 d a hs hf⟩

end Erdos366.Skeleton.Neutral
end

#print axioms Erdos366.Skeleton.Neutral.retagCost181
#print axioms Erdos366.Skeleton.Neutral.jointCost181
#print axioms Erdos366.Skeleton.Neutral.independent181
#print axioms Erdos366.Skeleton.Neutral.unrestrictedSigns181
