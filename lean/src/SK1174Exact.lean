import SK1098End
import SK1166End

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


open Gauss Finset Real
set_option maxHeartbeats 920000

variable {A B K : Type} [Field K] [Field B] [Finite A]
    {D : A → Type} [∀ a, Finite (D a)] (N : A → ℕ)
    {J P : Type} [Finite J] [Finite P] (Q : Arena K B)
    (freq : ∀ a, ℕ → D a → ℝ) (t : A → ℝ) (S b ε : ℝ)
    (y : J → ℝ) (f : P → ℝ)

theorem exact1174 (av : B → ℝ) (hQ : ∀ r n, av (Q.var r n) = exp (-r)) (a : A)
    (i : D a) (k : Fin (N a+1)) :
    av (roots1098 N Q freq t S b ε y f a i k) =
      exp (-(drop967 (t a) S (S^2) k * freq a k.val i / b)) := by
  cases k using Fin.cases with
  | zero =>
    rw [first967]
    exact hQ _ _
  | succ k =>
    rw [step967]
    simp only [roots1098,Fin.cases_succ]
    exact hQ _ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact1174
