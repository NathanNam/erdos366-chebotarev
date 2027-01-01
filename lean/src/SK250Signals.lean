import SK226End
import H57Deform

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
local notation "ν" => Var X ι
local notation "V" => MvPolynomial ν F
local notation "V₁" => MvPolynomial (Option ν) F

def signal250 (x : X) (s : S) : V :=
  R.signal MvPolynomial.C (sig MvPolynomial.X) s x

def marks250 (k : S → Fin (Nat.card X)) : V :=
  ∏ s, mark MvPolynomial.X s (k s)

def index250 (k : S → Fin (Nat.card X)) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (k i).val

theorem gear250 (x : X) (k : S → Fin (Nat.card X)) :
    R.trial.gears.coeff x k = marks250 (ι := ι) (F := F) k *
      ∏ s, (signal250 R x s) ^ (index250 k s) := by
  change (∏ s, mark MvPolynomial.X s (k s) * signal250 R x s ^ (k s).val) = _
  rw [Finset.prod_mul_distrib]
  rfl

omit [Fintype S] [Finite X] [Nonempty X] in
theorem sigEval250 (τ : F →+* ℂ) (z : ν → ℂ) (x : X) (s : S) :
    MvPolynomial.eval₂Hom τ z (signal250 R x s) = R.signal τ (sig z) s x := by
  simp [signal250,Rig.signal,sig]

omit [∀ s, Fintype (ι s)] [Finite X] [Nonempty X] in
theorem markEval250 (τ : F →+* ℂ) (z : ν → ℂ) (k : S → Fin (Nat.card X)) :
    MvPolynomial.eval₂Hom τ z (marks250 (ι := ι) (F := F) k) = ∏ s, mark z s (k s) := by
  rw [marks250,map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  unfold PowerPrice.mark
  split <;> simp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signal250
#print axioms Erdos366.Skeleton.Neutral.marks250
#print axioms Erdos366.Skeleton.Neutral.index250
#print axioms Erdos366.Skeleton.Neutral.gear250
#print axioms Erdos366.Skeleton.Neutral.sigEval250
#print axioms Erdos366.Skeleton.Neutral.markEval250
