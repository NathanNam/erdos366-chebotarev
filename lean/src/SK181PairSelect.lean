import SK181PairBox

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ
variable {K B : Type} [Field K] [NumberField K] [Field B]
  {a : Arena Qbar B} {H : ColdPrice Qbar} {ρ : PrimeLaws H} {t : ℝ}
  {i : K →+* Qbar} {u : FinPlace ℚ}

/-- Transfer an entire conditional law from the given pair distribution,
rather than choosing a new distribution for each test. -/
theorem pairSelect181 (ha : Extending a) (hm : Marginals (liftLaws ρ))
    (i : K →+* Qbar) (u : FinPlace ℚ) (z : PPlace K u.resPrime.val) (ht : 0 < t) :
    Nonempty (PairBox181 a H ρ i u z ht) := by
  obtain ⟨b,hb,hq⟩ := pairSlice181 ha H i u z ht
  let V := event H i u z
  let μ := (ρ u : Measure (Pair H u)).restrict V
  have hV : MeasurableSet V := (fiber_closed i z).measurableSet
  have hμ : μ.real Set.univ = z.val.place.weight :=
    (measureReal_restrict_apply_univ V).trans ((lift_mass ρ i u z).symm.trans (hm i u z))
  have hpos := hμ.symm ▸ z.val.place.weight_pos
  have : NeZero μ := ⟨fun h => by simp [h] at hpos⟩
  choose s hs using hq
  obtain ⟨q₀,h₀⟩ := (ae_restrict_mem (μ := (ρ u : Measure (Pair H u))) hV).exists
  let pick (q : Pair H u) := if h : q ∈ V then s q h else s q₀ h₀
  obtain ⟨m,hr,he⟩ := pairMean181 μ hpos pick
  refine ⟨⟨b,hb,m,hr,?_⟩⟩
  intro f g hf hg hfg
  let r : Pair H u → LocalPair Qbar u t := changeScale ht ∘ includePair
  have hr' : Measurable r := (scale_cont ht).measurable.comp include_cont.measurable
  have heq : (fun q => f (pick q)) =ᵐ[μ] g ∘ r := by
    filter_upwards [ae_restrict_mem hV] with q h
    dsimp only [pick]
    rw [dite_eq_left h]
    exact hfg _ _ (hs q h).1 (hs q h).2
  obtain ⟨C,hC⟩ := Mean.bdd_of_continuous hf
  have hi : Integrable (fun q => f (pick q)) μ :=
    Integrable.of_bound ((hg.comp hr').aestronglyMeasurable.congr heq.symm) C
      (Eventually.of_forall fun q => (Real.norm_eq_abs _).trans_le (hC _))
  have hevent : Empirical.event i t u {z} =
      {q : LocalPair Qbar u t | ∀ x, q.place (i x) = z.val.abv x} := by
    simp [Empirical.event]
  have hset : MeasurableSet (Empirical.event i t u {z}) := by
    rw [hevent, Set.ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_eq (place_cont (i x)) continuous_const).measurableSet
  have hpre : r ⁻¹' Empirical.event i t u {z} = V := by rw [hevent]; rfl
  rw [he f hf hi,hμ,integral_congr_ae heq,induced_eq]
  change _ = (∫ q in Empirical.event i t u {z}, g q ∂Measure.map r
    (ρ u : Measure (Pair H u))) / z.val.place.weight
  rw [setIntegral_map hset hg.aestronglyMeasurable hr'.aemeasurable,hpre]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairSelect181
