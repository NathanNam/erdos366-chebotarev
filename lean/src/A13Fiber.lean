import A13Topology

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}

variable {v : FinPlace K} {E : Type} [Field E] [NumberField E]

/-- Place marginal event for an arbitrary second embedded number field. -/
def fiber (H : ColdPrice A) (i : K →+* A) (v : FinPlace K)
    (j : E →+* A) (u : PPlace E v.resPrime.val) : Set (H.Sample i 1 v) :=
  {q | ∀ y, q.av (j y) = u.val.abv y}

theorem fiber_closed (j : E →+* A) (u : PPlace E v.resPrime.val) :
    IsClosed (fiber H i v j u) := by
  simp only [fiber,Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_eq (continuous_sample_av (j y)) continuous_const

theorem fiber_unique (q : H.Sample i 1 v) (j : E →+* A) :
    ∃! u : PPlace E v.resPrime.val, q ∈ fiber H i v j u := by
  obtain ⟨u,hu⟩ := sample_restrict q j
  simp only [Real.rpow_one] at hu
  refine ⟨u,hu,fun w hw => ?_⟩
  exact PPlace.abv_injective (AbsoluteValue.ext fun y => (hw y).symm.trans (hu y))

theorem fiber_clopen (j : E →+* A) (u : PPlace E v.resPrime.val) :
    IsClopen (fiber H i v j u) := by
  refine ⟨fiber_closed j u,isClosed_compl_iff.mp ?_⟩
  have he : (fiber H i v j u)ᶜ = ⋃ w : {w : PPlace E v.resPrime.val // w ≠ u},
      fiber H i v j w.val := by
    ext q
    rw [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨w,hw,_⟩ := fiber_unique q j
      exact ⟨⟨w,fun e => h (e ▸ hw)⟩,hw⟩
    · rintro ⟨w,hw⟩ hu
      exact w.property ((fiber_unique q j).unique hw hu)
  rw [he]
  exact isClosed_iUnion_of_finite fun w => fiber_closed j w.val

theorem continuous_indicator (j : E →+* A) (u : PPlace E v.resPrime.val) :
    Continuous ((fiber H i v j u).indicator (fun _ => (1 : ℝ))) :=
  continuous_const.indicator (by simp [(fiber_clopen (H := H) (i := i) j u).frontier_eq])

end
end Erdos366.Prices.Laws
