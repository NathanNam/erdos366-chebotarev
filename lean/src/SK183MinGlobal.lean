import SK183MinLocal

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Real NumberField Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (Basis finrank)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
local notation "std" => Pi.basisFun K J

/-- All finite constraints together with the archimedean logarithmic
radius t. This set is independent of any choice of gauge. -/
def boxed183 (F : FinPlace K → J → J → K) (w : FinPlace K → J → ℝ)
    (t : ℝ) : Set (J → K) :=
  {x | (∀ v, inside183 v (F v) (w v) x) ∧
       ∀ (v : InfinitePlace K) (i : J), v (x i) ≤ exp t}

/-- One rounding budget for all choices of the varying resonant
places. The mean of r may be any certified lower bound on box volume. -/
theorem globalBox183 (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ E : Place K → ℝ, ∀ (F : FinPlace K → J → J → K) (w : FinPlace K → J → ℝ),
      (∀ᶠ v in cofinite, F v = ⇑std ∧ w v = 0) →
      (∀ v : FinPlace K, v.abv ((std).det (F v)) = 1) →
      (∀ v ∉ A, ∀ i, ∃ a : K, v.abv a = exp (w v i)) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ ∑ i, w v i) → (∀ v, r (.inf v) ≤ 0) →
        ∃ g : Place K → (J → K) → ℝ, Good g ∧ Rounds g E ∧ cost g ≤ -m ∧
          ∀ t, ball g t = boxed183 F w t := by
  obtain ⟨E, -, -, hE⟩ := exists_roundBudget _ (hA.image Place.fin)
  refine ⟨E,?_⟩
  intro F w hc hd he r m hm hf hi
  choose g hg hd' he' hc' hbox using fun v => localBox183 v (F v) (w v) (hd v)
  let G : Place K → (J → K) → ℝ
    | .inf v => Gauge.sup (.inf v : Place K)
    | .fin v => g v
  have hG : Good G := by
    refine good_of_eventuallyEq ?_ good_sup (Place.eventually_iff_fin.mpr ?_)
    · rintro (v | v)
      · exact isGauge_sup _
      · exact hg v
    · exact hc.mono fun v hv => hc' v hv.1 hv.2
  refine ⟨G,hG,hE G hG.nonneg ?_,?_,?_⟩
  · rintro (v | v) hv hv'
    · simp at hv'
    · exact he' v (he v fun h => hv ⟨v,h,rfl⟩)
  · refine (hG.hasMean_logDet std).le hm.neg ?_
    rintro (v | v)
    · exact (logDet_sup_le_zero _).trans (neg_nonneg.mpr <| hi v)
    · exact (hd' v).trans (neg_le_neg (hf v))
  · intro t
    ext x
    constructor
    · intro hx
      refine ⟨fun v => (hbox v x).mp (latticeMem183 hx v),fun v i => ?_⟩
      refine (Gauge.le_sup (.inf v : Place K) x i).trans ?_
      simpa [arch] using hx (.inf v)
    · rintro ⟨hx,hi⟩ (v|v)
      · rw [arch_eq (by simp)]
        exact ciSup_le (hi v)
      · simpa [arch] using (hbox v x).mpr (hx v)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.boxed183
#print axioms Erdos366.Skeleton.Neutral.globalBox183
