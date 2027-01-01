import SK250Twist
import SK250Signals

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


open PowerPrice
variable {S X F : Type} [Field F] {ι : S → Type}
  [Fintype S] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]
  (R : Rig F X ι)
open Erdos366.Hermite
variable [Algebra ℚ F] (b : ℕ) (Z : Matrix S S (MvPolynomial (Var X ι) F))

/-- Keep the marker monomial and replace the tensor product of
signal powers by a single multivariate Hermite coefficient. -/
def wire250 (x : X) (k : S → Fin (Nat.card X)) : MvPolynomial (Option (Var X ι)) F :=
  MvPolynomial.rename some (marks250 (X := X) (ι := ι) (F := F) k) *
    Erdos366.Hermite.hermiteR b (fun s => MvPolynomial.rename some (signal250 R x s))
      (twist250 Z) (index250 (X:=X) k)

/-- Exactly the first coefficient requirement in deformation210. -/
theorem wireOne250 (x : X) :
    Erdos366.Prices.Cut.atOne (wire250 R b Z x) = R.trial.gears.coeff x := by
  funext k
  change Erdos366.Hermite.atOne (wire250 R b Z x k) = R.trial.gears.coeff x k
  rw [wire250,map_mul,hermiteR_specialize _ _ _ _ _ (twistOne250 Z),gear250]
  have hl (A : (MvPolynomial (Var X ι) F)) : Erdos366.Hermite.atOne (MvPolynomial.rename some A) = A :=
    padSpecialize226 A
  simp only [hl]

omit [Finite X] [Nonempty X] in
/-- No degree restriction at specialization or evaluation, including
the top marker power and the tuple of zeros. -/
theorem wireEval250 (τ : F →+* ℂ) (z : Option (Var X ι) → ℂ) (x : X)
    (k : S → Fin (Nat.card X)) :
    MvPolynomial.eval₂Hom τ z (wire250 R b Z x k) =
      (∏ s, PowerPrice.mark (z ∘ some) s (k s)) *
      hermite b (fun s => R.signal τ (sig (z ∘ some)) s x)
        ((1-z none) • Z.map (MvPolynomial.eval₂Hom τ (z ∘ some))) (index250 (X:=X) k) := by
  rw [wire250,map_mul,MvPolynomial.eval₂Hom_rename,markEval250,hermiteR_embedding,
    twistEval250]
  simp only [Function.comp_def,MvPolynomial.eval₂Hom_rename,sigEval250]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.wire250
#print axioms Erdos366.Skeleton.Neutral.wireOne250
#print axioms Erdos366.Skeleton.Neutral.wireEval250
