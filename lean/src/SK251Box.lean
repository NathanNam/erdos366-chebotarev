import SK251Coeff
import SK251Entry
import SK251Count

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


open Erdos366.Hermite Erdos366.Change Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] (C : I → ℝ) (b : ℕ) (y : I → ℂ) (Z : Matrix I I ℂ)

/-- The full sensor index cutoff is the assignment cardinality.
There is no upper bound on its size relative to the Hermite scale. -/
theorem box251 (X : Type) [Finite X] [Nonempty X]
    (hb : 0 < b) (hs : Z.IsSymm) (hn : ‖two251 C Z‖ < 1) :
    (∑ k : I → Fin (Nat.card X),
        (Real.exp (-(b:ℝ) * ∑ i, penalty (C i) ((k i).val / (b:ℝ))) *
          ‖hermite b y Z (index250 (X := X) k)‖)^2) ≤
      Real.exp (2*((b:ℝ)*Erdos366.Change.Q (two251 C Z) (one251 C y)/2 +
        (Fintype.card I:ℝ)*(1+Real.log (Nat.card X)))) := by
  have hX : 0 < Nat.card X := Nat.card_pos
  refine count251 hX _ _ (fun k => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_
  intro k
  have h := entry251 C b (Nat.card X) hb hX (index250 (X := X) k)
    (fun i => (k i).isLt) _ _ (coefficient251 C b y Z hb hs hn (index250 (X := X) k))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.box251
