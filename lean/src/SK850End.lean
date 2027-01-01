import SK849End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Matrix Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
variable {C : Type} [Fintype C] [DecidableEq C] {F : C → Type}
    [∀ i, Fintype (F i)]
variable [∀ i, DecidableEq (F i)] {I : Type} (b : ∀ i, Link I (F i))
variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
set_option maxHeartbeats 5200000

theorem physical850 (σ : (Σ i, F i) ≃ D) (e : D → I) (l g p q : D → ℝ)
    (hgi : Function.Injective g)
    (he : ∀ i j, (b i).e j = e (σ ⟨i,j⟩))
    (hg : ∀ i j, (b i).l j = g (σ ⟨i,j⟩))
    (hL : ∀ i j, 0 < ((b i).L j j).re ∧ (((b i).L j j).re : ℂ) = (b i).L j j)
    (hU : ∀ i j, 0 < ((b i).U j j).re ∧ (((b i).U j j).re : ℂ) = (b i).U j j)
    (hl : ∀ i t j, (b i).L t j ≠ 0 → l (σ ⟨i,j⟩) ≤ l (σ ⟨i,t⟩)) :
    ∃ w : Link I D, w.e = e ∧ w.l = g ∧
      (∀ i, 0 < (w.L i i).re ∧ ((w.L i i).re : ℂ) = w.L i i) ∧
      (∀ i, 0 < (w.U i i).re ∧ ((w.U i i).re : ℂ) = w.U i i) ∧
      (∀ t j, w.L t j ≠ 0 → l j ≤ l t) ∧
      ∀ x : X → D → ℂ, tax807 p q w + charge746 w x =
        ∑ i, (tax807 (fun j => p (σ ⟨i,j⟩)) (fun j => q (σ ⟨i,j⟩)) (b i) +
          charge746 (b i) (fun a j => x a (σ ⟨i,j⟩))) := by
  have hi : Function.Injective (fun z : Σ i, F i => (b z.1).l z.2) := by
    intro z z' h
    exact σ.injective (hgi ((hg z.1 z.2).symm.trans (h.trans (hg z'.1 z'.2))))
  let W := join848 b hi
  refine ⟨rename809 σ.symm W,?_,?_,?_,?_,?_,?_⟩
  · funext d
    obtain ⟨⟨i,j⟩,rfl⟩ := σ.surjective d
    simp only [rename809,Function.comp_apply,Equiv.symm_apply_apply]
    exact he i j
  · funext d
    obtain ⟨⟨i,j⟩,rfl⟩ := σ.surjective d
    simp only [rename809,Function.comp_apply,Equiv.symm_apply_apply]
    exact hg i j
  · intro d
    obtain ⟨⟨i,j⟩,rfl⟩ := σ.surjective d
    simp only [rename809,W,submatrix_apply,Equiv.symm_apply_apply,(diagonal848 b hi i j).1]
    exact hL i j
  · intro d
    obtain ⟨⟨i,j⟩,rfl⟩ := σ.surjective d
    simp only [rename809,W,submatrix_apply,Equiv.symm_apply_apply,(diagonal848 b hi i j).2]
    exact hU i j
  · intro t j h
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      lower848 b hi (l ∘ σ) hl (σ.symm t) (σ.symm j) h
  intro x
  have ht := sameTax809 σ.symm W (p ∘ σ) (q ∘ σ)
  have hc := sameCost809 σ.symm W (fun a => x a ∘ σ)
  have hcomp (z : D → ℝ) : (z ∘ σ) ∘ σ.symm = z := by funext d;simp
  have hx : (fun a => (x a ∘ σ) ∘ σ.symm) = x := by funext a d;simp
  rw [hcomp,hcomp] at ht
  rw [hx] at hc
  rw [ht,hc]
  unfold W
  rw [taxes849,charge849,sum_add_distrib]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.physical850
