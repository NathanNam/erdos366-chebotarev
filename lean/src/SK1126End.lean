import SK1125End
import SK1119End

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

def ideal1126 :=
  Erdos366.Head.state W.ρ (tail W.p) W.bs W.e W.μ (z ∘ some ∘ m ∘ align1074 W)
    (data1125 τ a u) (last1125 τ a u)

theorem transfer1126 (C : D → ℝ) {A ε M : ℝ}
    (hf : fit1068 W (τ.comp ι) C A ε M R Z)
    (ha : ∀ i j, ‖τ (a i j u)‖ ≤ A)
    (hz : z ∘ some ∘ m ∘ align1074 W ∈ disk W.ρ)
    (ht : ‖z none‖ ≤ Real.exp (-M)) :
    let Y := ray1113 W R ι m a (mirror1125 τ a) u
    let V := (1 - z none) • (placed1119 W ι m Z).map (eval₂Hom τ (z ∘ some))
    let s := ideal1126 W τ m a u z
    V.IsSymm ∧ ‖two251 C V‖ < 1 ∧
      |Q (two251 C V) (one251 C (eval₂Hom τ z ∘ Y))/2 - Q s.X s.W/2| < ε := by
  intro Y V s
  have hi : Erdos366.Chain.Inputs A (data1125 τ a u) (last1125 τ a u) W.bs.length := by
    rw [W.len]
    exact small1125 τ a u ha
  have hv : V = valueZ (Z.map (eval₂ (τ.comp ι) (z ∘ some ∘ m ∘ align1074 W))) (z none) := by
    have h := value1119 W ι m τ z Z
    rw [twistEval250] at h
    exact h
  have he := atValue1114 W R ι m a (mirror1125 τ a) τ z u
  change eval₂Hom τ z ∘ Y = line674 (τ.comp ι) (z ∘ some ∘ m ∘ align1074 W) (z none)
    (data1125 τ a u) (data1125 τ (mirror1125 τ a) u) (last1125 τ a u)
    R.ps W.e (R.B.map (τ.comp ι)) (eval₂ (τ.comp ι) (z ∘ some ∘ m ∘ align1074 W) ∘ R.r) at he
  rw [star1125] at he
  rw [hv,he]
  exact hf.2.2 _ hz _ _ hi _ ht

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ideal1126
#print axioms Erdos366.Skeleton.Neutral.transfer1126
