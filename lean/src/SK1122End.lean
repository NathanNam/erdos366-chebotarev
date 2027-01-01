import SK1121End
import SK251Box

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


open MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 1700000
set_option maxRecDepth 42000
variable {D F ν : Type} [Fintype D] [Field F] [Algebra ℚ F] {n : ℕ}
    (p : D → Fin (n+1) → ν) (b : ℕ)
    (Y : D → MvPolynomial (Option ν) F) (Z : Matrix D D (MvPolynomial ν F))

open Real PowerPrice Erdos366.Change Matrix
open scoped Matrix.Norms.L2Operator
variable (m : D → ℝ) (α : ℝ) (z : Option ν → ℂ)
    (hb : 0 < b) (hm : ∀ i, 0 < m i)
    (hz : ∀ i j, ‖z (some (p i j))‖ = exp (-(b:ℝ) * pen (m i * exp (-2*α)) b j.val))
    (σ : F →+* ℂ)

def overhead1122 (D : Type) [Fintype D] (n : ℕ) :=
  (Fintype.card D:ℝ) * (1 + log ((n+1 : ℕ):ℝ))

include hb hm hz in
theorem bound1122 :
    let C := fun i => -log (m i * exp (-2*α))/2
    let V := (1 - z none) • Z.map (eval₂Hom σ (z ∘ some))
    let y := eval₂Hom σ z ∘ Y
    V.IsSymm → ‖two251 C V‖ < 1 →
    (∑ k : D → Fin (n+1), ‖eval₂Hom σ z (block1115 p b Y Z k)‖^2) ≤
      exp (2*((b:ℝ)*Q (two251 C V) (one251 C y)/2 + overhead1122 D n)) := by
  intro C V y hs hn
  unfold overhead1122
  refine count251 (Nat.succ_pos n) _ _ (fun k => norm_nonneg _) ?_
  intro k
  rw [norm1121 p b Y Z k m α z hb hm hz σ]
  have h := entry251 C b (n+1) hb (Nat.succ_pos n) (order1115 k)
    (fun i => (k i).isLt) _ _ (coefficient251 C b y V hb hs hn (order1115 k))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.overhead1122
#print axioms Erdos366.Skeleton.Neutral.bound1122
