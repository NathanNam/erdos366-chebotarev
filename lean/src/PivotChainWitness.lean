import PivotChainGrade
import PivotActualPicks

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

open LiftChain Read366 Profile366
set_option maxRecDepth 3200
set_option maxHeartbeats 6200000

def genuine (T : Slots K M) (x y : K) : Prop :=
  ∃ C : Certified T x y 2 1,
    (∃ F : (fixedBatch T 2 1).Layout Nat.zero_lt_one 192 x y 2,
      F.old = expand 1 (C.F 0).old ∧ F.c = (C.F 0).c ∧ F.d = (C.F 0).d) ∧
    ∀ (g : Aut K), ∃ (e : Active (Actual.target T g) 1 ≃ Active (Actual.given T g) 1)
      (f : Active (Actual.outputs T g 192) 1 ≃ Active (Actual.inputs T g 192) 1),
      ∀ τ : K →ₐ[ℚ] ℂ,
        FourNonempty (slice (C.X τ) e) (slice (expand 1 (C.X τ)) f)

theorem test_mark (T : Slots K M) {x y : K} (C : Certified T x y 2 1) :
    genuine T x y := by
  obtain ⟨P,hc,hd,ho⟩ := smallest_grade T Nat.zero_lt_one 192 le_rfl x y (C.F 0)
  refine ⟨C,⟨P,ho,hc,hd⟩,?_⟩
  intro g
  obtain ⟨e,f,h⟩ := smallest_full T g
  exact ⟨e,f,fun τ => h (C.X τ)⟩

theorem concrete (A : ℤ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (T : Slots F 197) (e : F →ₐ[ℚ] ℂ) (ζ : F) (U : Idx → F),
      Polynomial.IsSplittingField ℚ F (enlarged A 197) ∧ ζ^2+ζ+1=0 ∧
      (∀ z : ℂ, evalInt z (coverPoly A) = ∏ i, (z-e (U i))) ∧
      Shape T 2 1 1 ∧ GradeLift T 2 1 1 ∧
      ∀ i, U i ≠ 0 ∧ genuine T (1-U i) (ζ-ζ^2*U i) := by
  obtain ⟨F,ff,nf,gf,T,e,ζ,U,hf,hz,hr,hi,_⟩ := Actual.example_field A
  refine ⟨F,ff,nf,gf,T,e,ζ,U,hf,hz,hr,smallest_shape T,smallest_grade T,fun i => ?_⟩
  obtain ⟨hu,⟨C⟩⟩ := hi i
  exact ⟨hu,test_mark T C⟩

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.test_mark
#print axioms Census.Pivot.concrete
