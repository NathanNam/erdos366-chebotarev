import SK1114End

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


open Matrix MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 1650000
set_option maxRecDepth 45000
variable {H D K F ν X : Type} [Fintype D] [DecidableEq D]
    [Field K] [Field F] {N : ℕ} (W : Plan692 H D N) {φ : K →+* ℂ}
    (ι : K →+* F) (m : Edge1074 D N → ν)
    (a c : D → Fin (N+1) → X → F)
local notation "P₀" => MvPolynomial (Option ν) F
local notation "f₀" => (MvPolynomial.C.comp ι : K →+* P₀)
local notation "t₀" => (MvPolynomial.X none : P₀)

def placed1119 (Z : Matrix D D (MvPolynomial H K)) : Matrix D D (MvPolynomial ν F) :=
  Z.map (eval₂Hom (C.comp ι) (MvPolynomial.X ∘ m ∘ align1074 W))

theorem value1119 {B : Type} [Field B] (τ : F →+* B) (z : Option ν → B)
    (Z : Matrix D D (MvPolynomial H K)) :
    (twist250 (placed1119 W ι m Z)).map (eval₂Hom τ z) =
      (1 - z none) • Z.map (eval₂Hom (τ.comp ι) (z ∘ some ∘ m ∘ align1074 W)) := by
  have he : (eval₂Hom τ (z ∘ some)).comp
      (eval₂Hom (C.comp ι) (MvPolynomial.X ∘ m ∘ align1074 W)) =
      eval₂Hom (τ.comp ι) (z ∘ some ∘ m ∘ align1074 W) := by
    ext <;> simp
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.map_apply,twist250,
    Matrix.of_apply,map_mul,map_sub,map_one,eval₂Hom_X',eval₂Hom_rename]
  exact congrArg ((1-z none) * ·) (DFunLike.congr_fun he (Z i j))

theorem symmetric1119 (Z : Matrix D D (MvPolynomial H K)) (hZ : Z.IsSymm) :
    (twist250 (placed1119 W ι m Z)).IsSymm := by
  apply twistSymm250
  exact hZ.map _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.placed1119
#print axioms Erdos366.Skeleton.Neutral.value1119
#print axioms Erdos366.Skeleton.Neutral.symmetric1119
