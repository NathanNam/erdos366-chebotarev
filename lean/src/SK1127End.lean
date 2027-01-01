import SK1126End
import SK1122End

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


open Matrix MvPolynomial Erdos366.Hermite Erdos366.Head Erdos366.Noise Erdos366.Change
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3400000
set_option maxRecDepth 65000
variable {H D K F ν X : Type} [Fintype D] [DecidableEq D] [Fintype H] [Field K]
    [Field F] [NumberField F] [IsGalois ℚ F] {N : ℕ} (W : Plan692 H D N)
    (τ : F →+* ℂ) (ι : K →+* F) (R : Run692 K W (τ.comp ι))
    (m : Edge1074 D N → ν) (a : D → Fin (N+1) → X → F) (u : X)
    (Z : Matrix D D (MvPolynomial H K)) (z : Option ν → ℂ)

open Real PowerPrice
variable {n : ℕ} (p : D → Fin (n+1) → ν) (b : ℕ)

def cost1127 (n : ℕ) (ε : ℝ) :=
  let s := ideal1126 W τ m a u z
  (b:ℝ)*(Q s.X s.W/2 + ε) + overhead1122 D n

theorem sector1127 (l : ℕ → D → ℝ) (α : ℝ) {A ε M : ℝ}
    (hb : 0 < b) (hl : ∀ i, 0 < l 0 i)
    (hp : ∀ i j, ‖z (some (p i j))‖ = exp (-(b:ℝ) * pen (l 0 i * exp (-2*α)) b j.val))
    (hf : fit1068 W (τ.comp ι) (middle923 l α) A ε M R Z)
    (ha : ∀ i j, ‖τ (a i j u)‖ ≤ A)
    (hz : z ∘ some ∘ m ∘ align1074 W ∈ disk W.ρ)
    (ht : ‖z none‖ ≤ exp (-M)) :
    (∑ k, ‖eval₂Hom τ z (block1115 p b (ray1113 W R ι m a (mirror1125 τ a) u)
        (placed1119 W ι m Z) k)‖^2) ≤ exp (2*cost1127 W τ m a u z b n ε) := by
  obtain ⟨hs,hn,hq⟩ := transfer1126 W τ ι R m a u Z z (middle923 l α) hf ha hz ht
  have lo := bound1122 p b (ray1113 W R ι m a (mirror1125 τ a) u)
    (placed1119 W ι m Z) (l 0) α z hb hl hp τ hs hn
  refine le_trans ?_ (le_trans lo ?_)
  · apply le_of_eq
    congr 1
    ext i
    simp
  apply exp_le_exp.mpr
  unfold cost1127
  dsimp only
  unfold middle923 at hq
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add <;> [skip;exact le_rfl]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg b)
  exact (sub_lt_iff_lt_add'.mp (abs_lt.mp hq).2).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cost1127
#print axioms Erdos366.Skeleton.Neutral.sector1127
