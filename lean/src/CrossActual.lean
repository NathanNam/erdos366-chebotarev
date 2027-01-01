import CrossNorm
import OwnerEmbed
import CrossAttain

/-! Exact polynomial for each auxiliary line of the final physical matrix.
The opposite block vanishes, and both identities use the same owner. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
open Global366.Mark24

variable {A : Net K Z n} {r : InfinitePlace K → A.S → ℝ}

def rowSq {S : Type} (Y : Matrix (Coord n S) (Coord n S) ℂ) (s : S) :=
  ∑ j : Fin (n+1), ‖Inputs.idealRow (fun l => Y (.inr s) l) (.inl j)‖^2 /
    coordWeight (.inl j : Coord n S)

def colSq {S : Type} (Y : Matrix (Coord n S) (Coord n S) ℂ) (s : S) :=
  ∑ j : Fin (n+1), ‖Y (.inl j) (.inr s)‖^2

def overlapAt (x y c d : K) (τ : K →ₐ[ℚ] ℂ) (g : Aut K) :=
  ‖gramPair (τ (g.symm c)) (τ (g.symm d)) (τ (g.symm x)) (τ (g.symm y))‖^2

theorem actual (hd : x*d-y*c=1) (hc : A.Corner) (ho : Owned A x y c d r)
    (τ : K →ₐ[ℚ] ℂ) (s : A.S) :
    ∃ (g : Aut K) (i : Fin (n+1)),
    let Y := limitRows A r τ
    let R := overlapAt x y c d τ g
    (rowSq Y s = G n i.val R ∧ colSq Y s = 0) ∨
    (rowSq Y s = 0 ∧ colSq Y s = G n (n-i.val) R) := by
  obtain ⟨g,i,h⟩ := embedded hc ho τ s
  refine ⟨g,i,?_⟩
  have he : hexA (τ (g.symm x)) (τ (g.symm y)) * hexB (τ (g.symm d)) -
      hexB (τ (g.symm y)) * hexA (τ (g.symm c)) (τ (g.symm d)) = 1 := by
    rw [hex_det]
    simpa only [map_mul,map_sub,map_one] using congrArg (fun z => τ (g.symm z)) hd
  have hr := row_norm he i
  have ht := column_norm he i
  rw [hex_norm] at hr ht
  dsimp only at h ⊢
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    constructor
    · unfold rowSq
      simp only [h₁]
      exact hr
    · simp [colSq,h₂]
  · right
    constructor
    · simp [rowSq,h₁]
    · unfold colSq
      simp only [h₂]
      exact ht

theorem budgets (hd : x*d-y*c=1) (hc : A.Corner) (ho : Owned A x y c d r)
    (τ : K →ₐ[ℚ] ℂ)
    (h : ∀ (g : Aut K) (i : Fin (n+1)), G n i.val (overlapAt x y c d τ g) < 2) :
    ColumnBudgetTwo (limitRows A r τ) ∧ RowBudgetTwo (limitRows A r τ) := by
  have aux (s : A.S) : colSq (limitRows A r τ) s < 2 ∧ rowSq (limitRows A r τ) s < 2 := by
    obtain ⟨g,i,hs⟩ := actual hd hc ho τ s
    rcases hs with ⟨hr,hc'⟩|⟨hr,hc'⟩
    · rw [hc',hr]
      exact ⟨by norm_num,h g i⟩
    · rw [hc',hr]
      exact ⟨h g ⟨n-i.val,by omega⟩,by norm_num⟩
  exact ⟨fun s => (aux s).1.le,fun s => (aux s).2.le⟩

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms actual
#print axioms budgets
