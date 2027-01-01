import SK809End
import SK808End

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


open Finset Real Matrix Erdos366.Register Erdos366.Chain Erdos366.Noise
variable {I D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
set_option maxHeartbeats 4800000
set_option maxRecDepth 28000

theorem ordered810 {y H B : ℝ} (hy : 0 < y) (hb : 0 ≤ B)
    (hH : B ≤ 2*H) (hr : 4*B ≤ y) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ {h : ℕ}, (h : ℝ) ≤ B → ∀ (σ : D ≃ Fin (h+1)) (t : Spacing.Data (h+1))
      {u : ℝ} (_ : 0 < u) (e : D → I) (l g : D → ℝ), Function.Injective g →
      (∀ i j, l i < l j → t.p (σ j) < t.p (σ i)) →
      (∀ i j, g i < g j → t.q (σ j) < t.q (σ i)) →
      ∃ w : Link I D, w.e = e ∧ w.l = g ∧
        (∀ i, 0 < (w.L i i).re ∧ ((w.L i i).re : ℂ) = w.L i i) ∧
        (∀ i, 0 < (w.U i i).re ∧ ((w.U i i).re : ℂ) = w.U i i) ∧
        (∀ j i, w.L j i ≠ 0 → l i ≤ l j) ∧
        ∀ f : X → ℂ,
          tax807 (fun i => Z^2*u*t.p (σ i)) (fun i => Z^2*u*t.q (σ i)) w +
            charge746 w (fun x i => t.x (f x) (σ i)) ≤
          Z^2*u * (interaction802 t + t.r/2 * log (y^2 + jointConstant*H*y) +
            t.r * (1 + rmean (fun x => ‖f x‖^2) - y^2)/(2*Z^2)) := by
  obtain ⟨Z,hz,h₁⟩ := priced808 (I:=I) (X:=X) hy hb hH hr
  refine ⟨Z,hz,?_⟩
  intro h hh σ t u hu e l g hi hl hg
  have hl₀ (i j) (he : (l ∘ σ.symm) i < (l ∘ σ.symm) j) : t.p j < t.p i := by
    simpa only [Equiv.apply_symm_apply] using hl (σ.symm i) (σ.symm j) he
  have hg₀ (i j) (he : (g ∘ σ.symm) i < (g ∘ σ.symm) j) : t.q j < t.q i := by
    simpa only [Equiv.apply_symm_apply] using hg (σ.symm i) (σ.symm j) he
  obtain ⟨w,we,wg,hL,hU,ho,hc⟩ := h₁ hh t hu (e ∘ σ.symm) (l ∘ σ.symm)
    (g ∘ σ.symm) (hi.comp σ.symm.injective) hl₀ hg₀
  refine ⟨rename809 σ w,?_,?_,fun i => hL (σ i),fun i => hU (σ i),?_,fun f => ?_⟩
  · funext i
    simp [rename809,we]
  · funext i
    simp [rename809,wg]
  · intro j i hji
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using ho (σ j) (σ i) hji
  have he := sameTax809 σ w (fun i => Z^2*u*t.p i) (fun i => Z^2*u*t.q i)
  have hq := sameCost809 σ w (fun x => t.x (f x))
  exact (congrArg₂ (· + ·) he hq).trans_le (hc f)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordered810
