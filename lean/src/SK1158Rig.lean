import SK1158Noise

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
set_option maxHeartbeats 3500000
set_option maxRecDepth 55000

variable {F X A S : Type} [Field F]
    (P : Finset Nat.Primes) (b : ℕ) (w : P → F)
    (hw : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
    (split : S → X ≃ A × letters996 P b)
    (x : S → A → F) (v : S → X → letters996 P b)

def coeff1158 (s : S) (i : Bool) (u : X) : F :=
  if i then word1135 P b w (v s u) else x s (split s u).1 + word1135 P b w (split s u).2

def rig1158 (env : Env X) (tap : View Plane X)
    (hz : tap.Has 0 id) (top : S → ℝ)
    (h : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
    (hi : ∀ s j, IsIntegral ℤ (x s j)) :
    Rig F X (fun _ : S => Bool) where
  env := env
  tap := tap
  top := top
  tap_zero := hz
  coeff := coeff1158 P b w split x v
  integral := by
    intro s i u
    have ht := phaseIntegral209 (torsion1145 P b w h)
    unfold coeff1158
    split
    · exact ht _
    · exact (hi _ _).add (ht _)

variable [Fintype A] [Nonempty A] [Fintype X] [Nonempty X] [Nonempty P]

omit [Nonempty X] in
include hw in
theorem direct1158 (hb : 2 ≤ b) (σ : F →+* ℂ) (s : S) :
    (𝔼 u, ‖σ (coeff1158 P b w split x v s false u)‖^2) ≤
      (1+1/(b:ℝ)^2)*(1 + 𝔼 j, ‖σ (x s j)‖^2) := by
  have he : (𝔼 u, ‖σ (coeff1158 P b w split x v s false u)‖^2) =
      𝔼 j : A × letters996 P b, ‖σ (x s j.1) + σ (word1135 P b w j.2)‖^2 := by
    apply Fintype.expect_equiv (split s)
    intro u
    simp [coeff1158]
  rw [he,← univ_product_univ,expect_product]
  refine le_trans (expect_le_expect fun j _ => wordBound1158 P b w hw hb σ (σ (x s j))) ?_
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const]

omit [Fintype A] [Nonempty A] [Nonempty P] in
include hw in
theorem unit1158 (σ : F →+* ℂ) (s : S) :
    (𝔼 u, ‖σ (coeff1158 P b w split x v s true u)‖^2) = 1 := by
  have hu (u : X) : ‖σ (coeff1158 P b w split x v s true u)‖ = 1 := by
    obtain ⟨k,hk,he⟩ := torsion1145 P b w hw (v s u)
    change ‖σ (word1135 P b w (v s u))‖ = 1
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,he,map_one]) hk.ne'
  simp only [hu,one_pow,Fintype.expect_const]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coeff1158
#print axioms Erdos366.Skeleton.Neutral.rig1158
#print axioms Erdos366.Skeleton.Neutral.direct1158
#print axioms Erdos366.Skeleton.Neutral.unit1158
