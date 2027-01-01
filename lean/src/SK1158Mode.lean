import SK1158Rig
import SK1158Limit
import SK1158States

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


open Erdos366.Noise Finset Real Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
set_option maxHeartbeats 3800000
set_option maxRecDepth 50000

variable {K F X A S : Type} [Field K] [Field F]
    (P : Finset Nat.Primes) (b : ℕ) (w : P → F)
    (hw : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
    (split : S → X ≃ A × letters996 P b)
    (e : K →+* F)
    (x : S → A → K) (v : S → X → letters996 P b)
    (t : (K →+* ℂ) → S → ℝ) [Fintype A]

def scale1158 (σ : K →+* ℂ) (s : S) : ℝ :=
  Real.sqrt ((1 + 𝔼 j, ‖σ (x s j)‖^2) + (t σ s)^2)

def rho1158 (σ : K →+* ℂ) (s : S) (i : Bool) : ℝ :=
  -log (scale1158 x t σ s) + if i then log (t σ s) else 0

variable [Nonempty A] [Fintype X] [Nonempty X] [Nonempty P]

include hw in
theorem moment1158 (hb : 2 ≤ b) (ht : ∀ φ s, 0 < t φ s)
    (σ : F →+* ℂ) (s : S) :
    (∑ i : Bool, exp (2*rho1158 x t (σ.comp e) s i) *
      (𝔼 u, ‖σ (coeff1158 P b w split (fun a => e ∘ x a) v s i u)‖^2)) ≤
      1 + 1/(b:ℝ)^2 := by
  let a := 1 + 𝔼 j, ‖(σ.comp e) (x s j)‖^2
  have ha : 0 < a := add_pos_of_pos_of_nonneg one_pos (expect_nonneg fun j _ => sq_nonneg _)
  have hp : 0 < a + (t (σ.comp e) s)^2 := by positivity
  rw [Fintype.sum_bool,unit1158 P b w hw]
  simp only [rho1158,Bool.false_eq_true,↓reduceIte,add_zero]
  exact twoMean1158 _ a _ _ _ (ht _ _) (Real.sqrt_pos.mpr hp)
    (Real.sq_sqrt hp.le) (le_add_of_nonneg_right (by positivity))
    (direct1158 P b w hw split (fun a => e ∘ x a) v hb σ s)

variable [Fintype S] [Fintype (Var X (fun _ : S => Bool) → Bool)]

theorem archMode1158 (hb : 2 ≤ b) (ht : ∀ φ s, 0 < t φ s)
    (env : Env X) (tap : View Plane X) (hz : tap.Has 0 id) (top : S → ℝ)
    (hi : ∀ a j, IsIntegral ℤ (e (x a j))) (m : S → ℝ) (hm : ∀ s, 0 < m s)
    (C₀ : ℝ) :
    let R := rig1158 P b w split (fun a => e ∘ x a) v env tap hz top hw hi
    R.trial.Arch e (fun σ => radiusP1158 (rho1158 x t σ) m (C₀ + 1/2) b)
      (fun _ => ∑ s, b * (m s / 2 * (1+1/(b:ℝ)^2))) id := by
  intro R
  exact arch1158 R e (C₀ + 1/2) b (rho1158 x t) m (fun _ => 1+1/(b:ℝ)^2)
    (by exact_mod_cast (by omega : 0 < b)) hm (moment1158 P b w hw split e x v t hb ht)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale1158
#print axioms Erdos366.Skeleton.Neutral.rho1158
#print axioms Erdos366.Skeleton.Neutral.moment1158
#print axioms Erdos366.Skeleton.Neutral.archMode1158
