import SK1620End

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


open WindowPrice
open scoped NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 970000
set_option maxRecDepth 11500
variable {C D : Type} [Fintype C] [Fintype D] {N : ℕ}
  (r : Readings E (C ⊕ D) G)
  (R : Matrix (Fin N) (Fin N) (𝓞 E))
  (U : Matrix (Fin N) D (𝓞 E)) (M : Matrix (Fin N) C (𝓞 E))
  (H : ℝ) (h : Fin N → ℝ)

theorem atScale1637 (hm : Function.Injective M.mulVec) (hr : ∀ i j, i < j → R i j = 0)
    (hn : ∀ i, R i i ≠ 0)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    (B : Test E r.env) (X Y W : Read Z.series (fun _ => r.env))
    (ha : Read.Interp (1/2) X Y W) :
    let A := common1616 R U M
    let F := B + extension r A (Sum.elim h (fun _ : D => H))
    let P := B + extension r A (Sum.elim (fun i => H-h i) (fun _ : D => 0))
    X ≤ F.read Z → Y ≤ P.read Z →
      Read.Interp (1/2) (F.read Z) (P.read Z)
        ((B + extension r (1 : Matrix (C ⊕ D) (C ⊕ D) (𝓞 E))
          (fun _ => H/2)).read Z ⊔ W) := by
  intro A F P hf hp
  let f := Sum.elim h (fun _ : D => H)
  let p := Sum.elim (fun i => H-h i) (fun _ : D => 0)
  have ht : (fun j => (1-1/2)*f j + (1/2)*p j) = fun _ => H/2 := by
    funext j
    cases j <;> simp only [f,p,Sum.elim_inl,Sum.elim_inr] <;> ring
  have hi := extensionMix187 r A f p (1/2)
  rw [ht] at hi
  have hz := ((Test.Mix.refl B (1/2)).add hi).interp Z (by constructor <;> norm_num)
  have eq : (B + extension r (1 : Matrix (C ⊕ D) (C ⊕ D) (𝓞 E)) (fun _ => H/2)).read Z =
      (B + extension r A (fun _ => H/2)).read Z := by
    rw [Test.read_add,Test.read_add,midpoint1620 r R U M H hm hr hn Z]
  rw [eq]
  exact (hz.sup ha).mono (sup_le le_rfl hf) (sup_le le_rfl hp) le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.atScale1637
