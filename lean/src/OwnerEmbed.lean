import OwnerEmbedCol
import OwnerEmbedRow

/-! Every scalar has one label and index controlling its physical
row and column simultaneously, at every embedding. -/

namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Net
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Ortho
variable {A : Net K Z n} {r : InfinitePlace K → A.S → ℝ}

theorem embedded (hc : A.Corner) (ho : Owned A x y c d r)
    (τ : K →ₐ[ℚ] ℂ) (s : A.S) :
    ∃ (g : Aut K) (i : Fin (n+1)),
    let X := τ (g.symm x)
    let Y' := τ (g.symm y)
    let C := τ (g.symm c)
    let D := τ (g.symm d)
    let M := powerMatrix n (hexA X Y') (hexB Y') (hexA C D) (hexB D)
    let N := powerMatrix n (hexB D) (-(hexB Y')) (-(hexA C D)) (hexA X Y')
    let L := Real.log (hexNorm X Y')
    let Y := limitRows A r τ
    ((∀ j, Inputs.idealRow (fun l => Y (.inr s) l) (.inl j) =
      (Real.exp (-gs n L i.val) : ℂ) * M i j) ∧ (∀ j, Y (.inl j) (.inr s) = 0)) ∨
    ((∀ j, Inputs.idealRow (fun l => Y (.inr s) l) (.inl j) = 0) ∧
      (∀ j, Y (.inl j) (.inr s) =
        -((Real.exp (-gs n 0 j.val) : ℂ) * N j i * (Real.exp (gs n L i.val) : ℂ)))) := by
  obtain ⟨g,i,hp,hs⟩ := ho s
  refine ⟨g,i,?_⟩
  rcases hs with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact Or.inl ⟨row_eval τ s g i hp hl,column_zero hc r τ s hr⟩
  · exact Or.inr ⟨row_zero r τ s hl,column_eval hc τ s g i hp hr⟩

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms embedded
