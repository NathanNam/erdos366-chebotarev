import SK686End
import SK674End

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


open Matrix MvPolynomial Erdos366.Chain
variable {I D R L : Type} [CommRing R] [CommRing L] [Fintype D] [DecidableEq D]
    (A : Subring L) (f : R →+* L) (z : I → L) (t : L)
set_option maxHeartbeats 4200000
set_option maxRecDepth 13000

omit [DecidableEq D] in
theorem mv687 (W : Matrix D D L) (a : D → L) (hw : ∀ i j, t * W i j ∈ A)
    (ha : ∀ i, a i ∈ A) (i : D) : t * (W *ᵥ a) i ∈ A := by
  rw [mulVec,dotProduct,Finset.mul_sum]
  exact A.sum_mem (fun j _ => by rw [← mul_assoc]; exact A.mul_mem (hw i j) (ha j))

variable [Fintype I] (ρ : I → ℝ) (T : Matrix D D ℂ)
    {σ : R →+* ℂ} {δ : ℝ} {bs : List (Link I D)} {ps : Program I D R}
    (a c : ℕ → D → L) (u : D → L)

theorem run687 (hp : Prepared ρ T σ δ bs ps)
    (hf : ∀ x, f x ∈ A) (hz : ∀ i, z i ∈ A) (ht : ∀ i, (1-t) * z i ∈ A)
    (ha : ∀ j i, a j i ∈ A) (hc : ∀ j i, c j i ∈ A) (hu : ∀ i, u i ∈ A) :
    ∀ i, output f z t a c u ps i ∈ A := by
  induction bs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact hu
    | cons => exact False.elim hp
  | cons b bs ih =>
    rcases ps with _ | ⟨⟨g,B⟩,ps⟩
    · exact False.elim hp
    obtain ⟨_,hb,_,hs⟩ := hp
    have h := ih hs
    have hW (W : Matrix D D (MvPolynomial I R)) (h0 : ∀ i j, constantCoeff (W i j) = 0)
        (w : D → L) (hw : ∀ i, w i ∈ A) (i : D) :
        (1-t) * (W.map (eval₂ f z) *ᵥ w) i ∈ A :=
      mv687 A _ _ _ (fun k j => gated686 A f z _ hf hz ht _ (h0 k j)) hw i
    intro i
    simp only [output,act,Triple.map,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,
      Function.comp_apply,mul_add]
    exact A.add_mem (A.add_mem (ha _ i) (A.mul_mem (hz _) (h i)))
      (A.add_mem (A.add_mem (hW B.A (fun k j => (legal686 b bs B hb k j).1) _ h i)
        (hW B.P (fun k j => (legal686 b bs B hb k j).2.1) _ (ha _) i))
        (hW B.Q (fun k j => (legal686 b bs B hb k j).2.2) _ (hc _) i))

theorem head687 (hp : Prepared ρ T σ δ bs ps)
    (hf : ∀ x, f x ∈ A) (hz : ∀ i, z i ∈ A) (ht : ∀ i, (1-t) * z i ∈ A)
    (ha : ∀ j i, a j i ∈ A) (hc : ∀ j i, c j i ∈ A) (hu : ∀ i, u i ∈ A)
    (e : D → I) (B : Matrix D D L) (hB : ∀ i j, B i j ∈ A)
    (r : D → MvPolynomial I R) (hr : ∀ i, constantCoeff (r i) = 0) (i : D) :
    line674 f z t a c u ps e B (eval₂ f z ∘ r) i ∈ A := by
  have h := run687 A f z t ρ T a c u hp hf hz ht ha hc hu
  have hW := mv687 A 1 B _ (fun k j => by rw [one_mul]; exact hB k j) h i
  rw [one_mul] at hW
  simp only [line674,Function.comp_apply,mul_add,← mul_assoc]
  exact A.add_mem (A.add_mem (A.mul_mem (hz _) (h _))
    (A.mul_mem (by rw [mul_comm];exact ht _) hW)) (gated686 A f z _ hf hz ht _ (hr i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mv687
#print axioms Erdos366.Skeleton.Neutral.run687
#print axioms Erdos366.Skeleton.Neutral.head687
