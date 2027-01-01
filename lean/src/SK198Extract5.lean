import SK198Extract2
import SK198Extract4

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Erdos366.HeadBlock Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366.Jet OAI.NumberTheory.Beal.Jets
variable {A ι : Type} [CommRing A] {k m a : ℕ}

theorem sameOutside198 {C : Type} [CommRing C] (φ : A →+* C) {X Y : Mat a A}
    (hX : IsUnit X) (hY : IsUnit Y) (he : X = Y) :
    outside φ _ hX = outside φ _ hY := by
  subst Y
  rfl

/-- Use a prescribed coordinate order for a block, uniformly for all
finite lists. In particular this permits the original symmetric-power
basis order and the singleton order, even if yOrd interlaces entries
differently within a block. -/
theorem orderedExtract198 (B : Erdos366.ManyBlocks.Plan k m) (X : Bases A B)
    (j : ℕ) (hj : j < k) (e : Fin a ≃ {i // owner B i = j}) :
    ∃ hX : IsUnit ((assemble B X).val.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)),
    ∀ {p : Nat.Primes} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (φ : A →+* (prism p).R F) {J : Type} [Fintype J] (τ : J → Erdos366.Layer.Slot p F)
      (q r : J → ℕ) (c : J → Fin m → F), Triangular B τ r c →
      Independent (τ ∘ Subtype.val) (fun i : {i // r i = j} => fun x => c i.val (e x).val) ∧
      ∀ u : ℝ, pieceCost B φ X τ q r c j u =
        signedCost (τ ∘ Subtype.val) (q ∘ Subtype.val) (outside φ _ hX)
          (fun i : {i // r i = j} => fun x => c i.val (e x).val)
          (fun x => u * Erdos366.ManyBlocks.shifted B 0 (e x).val) := by
  obtain ⟨l,f,Q,hQ,hread⟩ := extract198 B X j hj
  have ha : a = l := by simpa using Fintype.card_congr (e.trans f.symm)
  subst l
  let π := e.trans f.symm
  have he (x) : f (π x) = e x := f.apply_symm_apply (e x)
  have hU : IsUnit (Q.val.submatrix π π) := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp Q.property
  have hB : Q.val.submatrix π π =
      (assemble B X).val.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) := by
    ext i z
    simp only [Matrix.submatrix_apply,hQ,Function.comp_apply,he]
  have hX := hB ▸ hU
  refine ⟨hX,?_⟩
  intro p F _ _ _ φ J _ τ q r c ht
  obtain ⟨hi,hval⟩ := hread φ τ q r c ht
  constructor
  · have hp := independentPerm198 _ _ hi π
    simp only [Function.comp_def,he] at hp
    exact hp
  intro u
  rw [hval]
  have hp := signedPerm198 φ Q.val Q.property π hU _ (q ∘ Subtype.val) _ hi
    (fun x => u * Erdos366.ManyBlocks.shifted B 0 (f x).val)
  rw [sameOutside198 φ hU hX hB] at hp
  simp only [Function.comp_def,he] at hp
  exact hp.symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sameOutside198
#print axioms Erdos366.Skeleton.Neutral.orderedExtract198
