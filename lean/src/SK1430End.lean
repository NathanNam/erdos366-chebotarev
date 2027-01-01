import SK1429End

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


open Matrix Finset Erdos366.Chain
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 4400000
variable {ι : Type} [Fintype ι] [DecidableEq ι] (w : Link Unit ι)

theorem retie1430 (x y z l r : ι → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ha : ∀ i j, w.L i j ≠ 0 → x j ≤ x i)
    (hd : ∀ i, 0 < (w.L i i).re ∧ (w.L i i).im = 0 ∧
      0 < (w.U i i).re ∧ (w.U i i).im = 0)
    (hx₁ : ∀ i j, l i < l j → x i < x j)
    (hx₂ : ∀ i j, r i < r j → w.l i < w.l j)
    (hy₁ : ∀ i j, l i < l j → y i < y j)
    (hz₂ : ∀ i j, r i < r j → z i < z j) :
    ∃ b : Link Unit ι, b.l = z ∧ (∀ i j, b.L i j ≠ 0 → y j ≤ y i) ∧
      (∀ i, 0 < (b.L i i).re ∧ (b.L i i).im = 0 ∧
        0 < (b.U i i).re ∧ (b.U i i).im = 0) ∧
      (∀ (X : Type) [Fintype X] (f : X → ι → ℂ), charge746 b f = charge746 w f) ∧
      (∀ p q : ℝ → ℝ, tax807 (p ∘ l) (q ∘ r) b = tax807 (p ∘ l) (q ∘ r) w) := by
  obtain ⟨L,hL,dL,gL,pL⟩ := replace1429 w.L x y l hx hy ha
    (fun i => ⟨(hd i).1,(hd i).2.1⟩) hx₁ hy₁
  have hu : ∀ i j, w.Uᴴ i j ≠ 0 → w.l j ≤ w.l i := by
    intro i j h
    exact w.hu j i (fun e => h (by simp [e]))
  have du (i : ι) : 0 < (w.Uᴴ i i).re ∧ (w.Uᴴ i i).im = 0 := by
    simpa using (hd i).2.2
  obtain ⟨U,hU,dU,gU,pU⟩ := replace1429 w.Uᴴ w.l z r w.hi hz hu du hx₂ hz₂
  have gn : w.G = (Uᴴ)ᴴ⁻¹ * Uᴴ⁻¹ := by
    rw [w.gu,← Matrix.mul_inv_rev,← Matrix.mul_inv_rev,conjTranspose_conjTranspose]
    rw [conjTranspose_conjTranspose] at gU
    rw [gU]
  let b : Link Unit ι := { w with
    L := L, U := Uᴴ, l := z, gu := gn, gl := gL.trans w.gl, hi := hz,
    hu := fun i j h => hU j i (fun e => h (by simp [e])) }
  refine ⟨b,rfl,hL,?_,fun _ _ _ => rfl,?_⟩
  · intro i
    refine ⟨(dL i).1,(dL i).2,?_⟩
    simpa [b] using dU i
  · intro p q
    have hq := pU q
    simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re] at hq
    simp only [tax807,b,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
      sum_add_distrib,Function.comp_apply,pL p,hq]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.retie1430
