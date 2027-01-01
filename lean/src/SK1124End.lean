import SK1123End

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


open Gauss MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 2400000
set_option maxRecDepth 65000
variable {Λ X F J : Type} [Field F] [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (T : Trial F J X)
    (r : ∀ a, D a → Fin (N a+1) → X → F) (n : ℕ) (H : ℝ)
    (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))


variable [Algebra ℚ F] (b : ℕ) (Y : ∀ a, X → D a → MvPolynomial (Option (Layout1106 D N J n)) F)
    (Z : ∀ a, Matrix (D a) (D a) (MvPolynomial (Layout1106 D N J n) F))



theorem squares1124 (σ : F →+* ℂ) (z : Option (Layout1106 D N J n) → ℂ) (u : X) :
    (∑ᶠ k, ‖eval₂Hom σ z (array1118 N T r n H hr b Y Z u k)‖^2) =
      (∑ᶠ j, ‖eval₂Hom σ (z ∘ some ∘ aux1106 N) (T.gears.coeff u j)‖^2) *
        ∏ a, ∑ k, ‖eval₂Hom σ z (block1115 (marker1117 (D:=D) (J:=J) N n a) b (Y a u) (Z a) k)‖^2 := by
  refine squares1123 (pick1117 N T r n H hr) (fun k => eval₂Hom σ z (array1118 N T r n H hr b Y Z u k))
    (fun j => eval₂Hom σ (z ∘ some ∘ aux1106 N) (T.gears.coeff u j)) (fun a k =>
    eval₂Hom σ z (block1115 (marker1117 (D:=D) (J:=J) N n a) b (Y a u) (Z a) k)) ?_
  intro i
  unfold array1118
  rw [map_mul,eval₂Hom_rename,eval₂Hom_rename]
  apply congrArg (_ * ·)
  rw [map_prod]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.squares1124
