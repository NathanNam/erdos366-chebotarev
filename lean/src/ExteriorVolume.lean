import Exterior

/-! Every active matching gives an embedded volume factor, including
when one or both active sets are empty. The original packet order can
be retained, since the interchange only permutes columns. -/
namespace Global366.SlotEnergy.Component.Exterior
open Module Submodule Away Volume Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K V W I J : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype I] [Fintype J]

theorem match_change {old : I → V} {new : J → V} (e : J ≃ I)
    (D : RowBasis K old new) (E : RowBasis K (old ∘ e) new) :
    D.change.submatrix id e = E.change := by
  ext j i
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp E.independent
    (fun t => D.change j (e t) - E.change j t) _ i
  have hd := D.coordinates j
  rw [← Equiv.sum_comp e] at hd
  simp only [sub_smul,Finset.sum_sub_distrib,Function.comp_apply,← hd]
  exact sub_eq_zero.mpr (E.coordinates j)

theorem matched {old : I → V} {new : J → V} (e : J ≃ I)
    (D : RowBasis K old new) (σ : K →+* ℂ)
    (he : ∃ E : RowBasis K (old ∘ e) new, Built (E.change.map σ)) (l : J ≃ I) :
    Built ((D.change.submatrix id l).map σ) := by
  obtain ⟨E,hE⟩ := he
  rw [← match_change e D E] at hE
  have hb := hE.reorder (Equiv.refl J) (e.trans l.symm)
  convert hb using 1
  ext i j
  simp

theorem embedded_shear {r : I → V} {s : J → W}
    (hr : LinearIndependent K r) (hs : LinearIndependent K s)
    (F : V →ₗ[K] W) (h : ∀ i, F (r i) ∈ span K (Set.range s)) (σ : K →+* ℂ) :
    ∃ E : RowBasis K (shearRows r s F) (pureRows r s), Built (E.change.map σ) := by
  obtain ⟨C,E,_,he⟩ := shear_explicit hr hs F h
  refine ⟨E,?_⟩
  rw [he]
  have eq : (Matrix.fromBlocks 1 C 0 1 : Matrix (I ⊕ J) (I ⊕ J) K).map σ =
      Matrix.fromBlocks 1 (C.map σ) 0 1 := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply,apply_ite σ]
  rw [eq]
  exact Built.upShear _

variable (v : Basis I K V) (w : Basis J K W) (a : I → ℕ) (b : J → ℕ)

theorem raise_built (h : ∀ i j, b j ≤ a i) (ι : W →ₗ[K] V) (k : ℕ)
    (D : RowBasis K (raiseMap ι ∘ pureRows (atLevel a v k) (atLevel b w k))
      (pureRows (atLevel b w k) (atLevel a v k)))
    (σ : K →+* ℂ) (l : ({j // k ≤ b j} ⊕ {i // k ≤ a i}) ≃
                        ({i // k ≤ a i} ⊕ {j // k ≤ b j})) :
    Built ((D.change.submatrix id l).map σ) := by
  apply matched (Equiv.sumComm _ _) D σ _ l
  have he : (raiseMap ι ∘ pureRows (atLevel a v k) (atLevel b w k)) ∘
      (Equiv.sumComm _ _) = shearRows (atLevel b w k) (atLevel a v k) ι := by
    funext z
    cases z <;> simp [pureRows,raiseMap,shearRows]
  rw [he]
  apply embedded_shear (active_free w b k) (active_free v a k)
  intro j
  rw [← cut_span]
  apply SymBlock.Other.outside ι _ _ (raise_guard v w a b h k)
  exact subset_span ⟨j.val,j.property,rfl⟩

theorem lower_built (h : ∀ i j, a i ≤ b j) (π : V →ₗ[K] W) (k : ℕ)
    (D : RowBasis K (lowerMap π ∘ pureRows (atLevel a v k) (atLevel b w k))
      (pureRows (atLevel a v k) (atLevel b w k)))
    (σ : K →+* ℂ) (l : Equiv.Perm ({i // k ≤ a i} ⊕ {j // k ≤ b j})) :
    Built ((D.change.submatrix id l).map σ) := by
  apply matched (Equiv.refl _) D σ _ l
  have he : (lowerMap π ∘ pureRows (atLevel a v k) (atLevel b w k)) ∘
      (Equiv.refl _) = shearRows (atLevel a v k) (atLevel b w k) (-π) := by
    funext z
    cases z <;> simp [pureRows,lowerMap,shearRows]
  rw [he]
  apply embedded_shear (active_free v a k) (active_free w b k)
  intro i
  rw [← cut_span]
  apply SymBlock.Other.outside (-π) _ _ (lower_guard v w a b h k)
  exact subset_span ⟨i.val,i.property,rfl⟩

end
end Global366.SlotEnergy.Component.Exterior
open Global366.SlotEnergy.Component.Exterior
#print axioms match_change
#print axioms matched
#print axioms embedded_shear
#print axioms raise_built
#print axioms lower_built
