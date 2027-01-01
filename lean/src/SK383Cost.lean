import SK383Scale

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


open scoped Matrix.Norms.L2Operator
variable {A : Type} [CommRing A] (φ : A →+* ℂ)

theorem cost383 (C : Fin 2 → ℝ) (D a b : A) (w : Raw337 A)
    (ha : ‖(Real.exp (-C 0):ℂ)*φ a‖ = 1)
    (hb : ‖(Real.exp (-C 1):ℂ)*φ b‖ = 1)
    (hx : ‖block341 (φ D) (map337 φ w)‖ < 1) :
    let y := φ ∘ line382 (twist337 a b w)
    let W := ((1-D) • matrix382 (twist337 a b w).x).map φ
    W.IsSymm ∧ ‖two251 C W‖ < 1 ∧
      Erdos366.Change.Q (two251 C W) (one251 C y) = value338 (φ D) (map337 φ w) := by
  rw [blockNorm341] at hx
  have h := rotate294 ((1-φ D)*φ w.x) (φ w.u) (φ w.v) _ _ hx ha hb
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [evalMat383]
    exact sym292 _
  · rw [scale383,swap292,pairNorm241]
    exact h.1
  · rw [scale383,evalVec383]
    exact h.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cost383
