import SK252End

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


open PowerPrice Erdos366.Hermite
variable {F A S X : Type} [Field F] [Field A] {ι : S → Type}

theorem twistMap255 {ν : Type} (Z : Matrix S S (MvPolynomial ν F))
    (τ : F →+* A) (z : Option ν → A) :
    (twist250 Z).map (MvPolynomial.eval₂Hom τ z) =
      (1-z none) • Z.map (MvPolynomial.eval₂Hom τ (z ∘ some)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.map_apply,
    twist250,Matrix.of_apply,map_mul,map_sub,map_one,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_rename]

theorem markMap255 [Fintype S] (τ : F →+* A) (z : Var X ι → A)
    (k : S → Fin (Nat.card X)) :
    MvPolynomial.eval₂Hom τ z (marks250 (ι := ι) (F := F) k) =
      ∏ s, PowerPrice.mark z s (k s) := by
  rw [marks250,map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  unfold PowerPrice.mark
  split <;> simp

variable [∀ s, Fintype (ι s)] (R : Rig F X ι)

theorem sigMap255 (τ : F →+* A) (z : Var X ι → A) (x : X) (s : S) :
    MvPolynomial.eval₂Hom τ z (signal250 R x s) = R.signal τ (sig z) s x := by
  simp [signal250,Rig.signal,sig]

/-- Evaluate the actual deformed wire over the target field. The
Hermite coefficient and the original marker monomial remain separate,
including the factor arising from the auxiliary variable. -/
theorem wireMap255 [Fintype S] [Algebra ℚ F] [Algebra ℚ A]
    (b : ℕ) (Z : Matrix S S (MvPolynomial (Var X ι) F))
    (τ : F →+* A) (z : Option (Var X ι) → A) (x : X)
    (k : S → Fin (Nat.card X)) :
    MvPolynomial.eval₂Hom τ z (wire250 R b Z x k) =
      (∏ s, PowerPrice.mark (z ∘ some) s (k s)) *
      hermiteR b (fun s => R.signal τ (sig (z ∘ some)) s x)
        ((1-z none) • Z.map (MvPolynomial.eval₂Hom τ (z ∘ some))) (index250 (X:=X) k) := by
  rw [wire250,map_mul,MvPolynomial.eval₂Hom_rename,markMap255,hermiteR_map,twistMap255]
  simp only [Function.comp_def,MvPolynomial.eval₂Hom_rename,sigMap255]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.twistMap255
#print axioms Erdos366.Skeleton.Neutral.markMap255
#print axioms Erdos366.Skeleton.Neutral.sigMap255
#print axioms Erdos366.Skeleton.Neutral.wireMap255
