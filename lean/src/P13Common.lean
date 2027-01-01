import P13Descent
import P13Fields

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}
variable [CharZero A] {F : Type} [Field F] [NumberField F] {j : F →+* A}
variable {v : FinPlace ℚ}

variable [Algebra.IsAlgebraic ℚ A]

/-- The finite intersection step. The compositum depends only on the
finite family of embeddings. The tests need not form a finite family. -/
theorem fits_finite (hf : ∀ {K : Type} [Field K] [NumberField K] (i : K →+* A), AllTests H i)
    (s : Finset (Input A)) :
    ∃ ν : PrimeLaws H, ∀ d ∈ s, Fits ν d.embedding := by
  obtain ⟨F,hF,nF,j,e,he⟩ := common_field (fun r : s => r.val.source)
    (fun r => r.val.embedding)
  obtain ⟨ν,hν⟩ := fits_below (hf j)
  refine ⟨ν,fun d hd => ?_⟩
  have hx := hν (e ⟨d,hd⟩)
  rw [he] at hx
  exact hx

/-- A single family of laws, chosen before the coefficient field. -/
theorem fits_all (hf : ∀ {K : Type} [Field K] [NumberField K] (i : K →+* A), AllTests H i) :
    ∃ ν : PrimeLaws H, ∀ {K : Type} [Field K] [NumberField K] (i : K →+* A),
      Fits ν i := by
  let C (d : Input A) := {ν : PrimeLaws H | Fits ν d.embedding}
  have hc (d : Input A) : IsClosed (C d) := fits_closed _
  have hn (s : Finset (Input A)) : (⋂ d ∈ s, C d).Nonempty := by
    obtain ⟨ν,hν⟩ := fits_finite hf s
    exact ⟨ν,Set.mem_iInter₂.mpr hν⟩
  obtain ⟨ν,hν⟩ := CompactSpace.iInter_nonempty hc hn
  refine ⟨ν,?_⟩
  intro K hK nK i
  exact Set.mem_iInter.mp hν ⟨K,hK,nK,i⟩

end
end Erdos366.Prices.Laws
