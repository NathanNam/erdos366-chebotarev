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

variable {ν X : Type} [Finite ν] [Finite X]

/-- Polynomial readings of any good lift are forced by its constant
tensor values. This applies independently to the formal and the
specialized variable sets. -/
theorem pairValue181 {A : Type} [Field A] {v : AbsoluteValue A ℝ}
    {Q : PlanePrice v} (r : Lifted Q) {D : Interp.Family ν A} (hD : IsGauss Q D)
    (L : Layout Plane X) (P : X → MvPolynomial ν A) (w : ν → ℝ) :
    r.lab.price.real L (r.arena.eval w ∘ P) = Torus.polyValue D L P w := by
  rw [← polynomial_value]
  by_cases hp : P = 0
  · have hz : insertPoly ∘ P = (0 : X → RatFunField ν A) :=
      hp ▸ funext fun _ => map_zero _
    simp only [Torus.polyValue, hz, FlexPrice.real_zero]
  exact tendsto_nhds_unique (converges r w L P hp) (hD.2.2.2.2.1 w L P hp)

/-- The *same* regular mean of the compact thermal lifts reads the
conditional value in the selected two-state bound at each finite
temperature, for all finite polynomial tensor tests simultaneously. -/
theorem pairRead181 {z : PPlace K u.resPrime.val} {ht : 0 < t}
    (b : PairBox181 a H ρ i u z ht)
    {R : LocalPair Qbar u t → Interp.Family ν Qbar} (hR : ∀ q, IsGauss q.price (R q))
    (L : Layout Plane X) (P : X → MvPolynomial ν Qbar) (w : ν → ℝ) :
    b.mean (fun s => (b.box.lab s).price.real L (a.eval w ∘ P)) =
      (∫ q in Empirical.event i t u {z}, Torus.polyValue (R q) L P w
        ∂(induced (liftLaws ρ) ht u : Measure (LocalPair Qbar u t))) / z.val.place.weight := by
  refine b.agrees _ _ (b.box.continuous_price _ _) ?_ ?_
  · by_cases hp : P = 0
    · have hz : insertPoly ∘ P = (0 : X → RatFunField ν Qbar) :=
        hp ▸ funext fun _ => map_zero _
      simp only [Torus.polyValue, hz, FlexPrice.real_zero]
      exact measurable_const
    exact measurable_of_tendsto_metrizable
      (fun n => measurable_approx (fun q : LocalPair Qbar u t => q.price)
        (fun {_} _ M T => (price_cont M T).measurable) w L P hp n)
      (tendsto_pi_nhds.mpr fun q => (hR q).2.2.2.2.1 w L P hp)
  · intro s q hav he
    exact pairValue181 ⟨B,a,b.box.lab s,b.box.good s,hav,he⟩ (hR q) L P w

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairValue181
#print axioms Erdos366.Skeleton.Neutral.pairRead181
