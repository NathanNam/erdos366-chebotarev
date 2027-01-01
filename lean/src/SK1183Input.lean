import SK1167Ray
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


open Matrix MvPolynomial Erdos366.Hermite Erdos366.Chain
set_option maxHeartbeats 4500000
set_option maxRecDepth 67000
variable {H D K F ν X : Type} [Fintype D] [DecidableEq D] [Fintype H]
    [Field K] [Field F] {N : ℕ} (W : Plan692 H D N) {φ : K →+* ℂ}
    (R : Run692 K W φ) (ι : K →+* F) (m : Edge1074 D N → ν)
    (a c : D → Fin (N+1) → X → F)
local notation "P₀" => MvPolynomial (Option ν) F
local notation "f₀" => (MvPolynomial.C.comp ι : K →+* P₀)
local notation "t₀" => (MvPolynomial.X none : P₀)

def input1183 (u : X) (i : D) : P₀ :=
  axes1113 W m (W.e i) *
    Erdos366.Chain.output f₀ (axes1113 W m) t₀ (reverse1111 (point1113 a u))
      (reverse1111 (point1113 c u)) (point1113 a u (Fin.last N)) R.ps i

variable {B : Type} [Field B] (τ : F →+* B) (z : Option ν → B)

theorem value1183 (u : X) (i : D) :
    eval₂Hom τ z (input1183 W R ι m a c u i) =
      input1167 W R ι m a c τ z u i := by
  let y := z ∘ some ∘ m ∘ align1074 W
  have hf : (eval₂Hom τ z).comp f₀ = τ.comp ι := by ext; simp
  have hy : eval₂Hom τ z ∘ axes1113 W m = y := by
    funext h
    simp [axes1113,y]
  have ho := congrFun (Erdos366.Chain.output_map (eval₂Hom τ z) f₀
    (axes1113 W m) t₀ (reverse1111 (point1113 a u)) (reverse1111 (point1113 c u))
    (point1113 a u (Fin.last N)) R.ps) i
  simp only [hf,hy,eval₂Hom_X',back1114] at ho
  have ht : eval₂Hom τ z ∘ point1113 a u (Fin.last N) =
      fun k => τ (a k (Fin.last N) u) := by funext k; simp [point1113]
  rw [ht] at ho
  rw [input1183,map_mul]
  exact congrArg₂ (· * ·) (congrFun hy (W.e i)) ho


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.input1183
#print axioms Erdos366.Skeleton.Neutral.value1183
