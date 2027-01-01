import SK250Radii
import SK250Wire
import SK250Scale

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
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 7200000
variable {F : Type} [Field F] [Algebra ℚ F]

omit [Fintype X] [Nonempty X] [Fintype J] in
/-- Exact pointwise marker cost on the actual torus of deformation210.
Signal shifts, the extra radius and all root phases remain free. -/
theorem norm250 {r : ℝ} (hr : 0 < r) (R : Rig F (P.Assign r) P.Term)
    (B : ℕ) (hB : 0 < B) (Z : Matrix D D (MvPolynomial ν[r] F))
    (α : ℝ) (χ : ν[r] → F) (hχ : phases209 χ)
    (τ : F →+* ℂ) (z : Option ν[r] → ℂ) (s : ν[r] → ℝ) (M : ℝ)
    (hs : ∀ i k, s (.inr (i,k)) = 0)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l)))
    (x : P.Assign r) (k : D → Fin (Nat.card (P.Assign r))) :
    let u := fun o => τ (lift209 χ o) * z o
    let m := fun i => P.weight i * Real.exp (-2*α)
    ‖MvPolynomial.eval₂Hom τ u (wire250 R B Z x k)‖ =
      Real.exp (-(B:ℝ) * ∑ i, penalty (-(Real.log (r*m i/B))/2) ((k i).val / (B:ℝ))) *
        ‖hermite B (fun i => R.signal τ (sig (u ∘ some)) i x)
          ((1-z none) • Z.map (MvPolynomial.eval₂Hom τ (u ∘ some)))
          (index250 (X := P.Assign r) k)‖ := by
  intro u m
  have h₀ : u none = z none := by simp [u,lift209]
  have ha := attenuation250 (u ∘ some) m r B hr hB
    (fun i => mul_pos (P.weight_pos i) (Real.exp_pos _))
    (radii250 P r α χ hχ τ z s M hs hz) k
  rw [wireEval250, norm_mul, ha, h₀]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.norm250
