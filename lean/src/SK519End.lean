import SK518End
import SK383End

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
variable {I L : Type} [Fintype I] [DecidableEq I] [CommRing L]

theorem cost519 (φ : L →+* ℂ) (C : Fin 2 × I → ℝ) (D : L)
    (a b : I → L) (w : I → Raw337 L)
    (ha : ∀ k, ‖(Real.exp (-C (0,k)):ℂ)*φ (a k)‖ = 1)
    (hb : ∀ k, ‖(Real.exp (-C (1,k)):ℂ)*φ (b k)‖ = 1)
    (hx : ∀ k, ‖block341 (φ D) (map337 φ (w k))‖ < 1) :
    let z := fun k => twist337 (a k) (b k) (w k)
    let y := fun i : Fin 2 × I => φ (line382 (z i.2) i.1)
    let W := ((1-D) • Matrix.blockDiagonal (fun k => matrix382 (z k).x)).map φ
    W.IsSymm ∧ ‖two251 C W‖ < 1 ∧
      Erdos366.Change.Q (two251 C W) (one251 C y) = ∑ k, value338 (φ D) (map337 φ (w k)) := by
  intro z y W
  let c := fun k => (z k).x
  let v := vertex279 C c φ (φ D)
  have h (k : I) : ‖v k‖ < 1 ∧
      Erdos366.Change.Q (matrix382 (v k)) ![one251 C y (0,k),one251 C y (1,k)] =
        value338 (φ D) (map337 φ (w k)) := by
    have ht := hx k
    rw [blockNorm341] at ht
    have hv : v k = ((Real.exp (-C (0,k)):ℂ)*φ (a k))*((Real.exp (-C (1,k)):ℂ)*φ (b k))*
        ((1-φ D)*φ (w k).x) := by
      simp only [v,vertex279,c,z,twist337,map_mul]
      ring
    have hu : one251 C y (0,k) = (Real.exp (-C (0,k)):ℂ)*φ (a k)*φ (w k).u := by
      simp [one251,y,z,line382,twist337,mul_assoc]
    have hw : one251 C y (1,k) = (Real.exp (-C (1,k)):ℂ)*φ (b k)*φ (w k).v := by
      simp [one251,y,z,line382,twist337,mul_assoc]
    rw [hv,hu,hw]
    exact rotate294 ((1-φ D)*φ (w k).x) (φ (w k).u) (φ (w k).v) _ _ ht (ha k) (hb k)
  constructor
  · unfold W
    rw [entries518]
    exact symm279 (fun k => (1-φ D)*φ (c k))
  · have hh := norm279 v (fun k => (h k).1)
    unfold W
    rw [scale518]
    refine ⟨hh,(quad279 v (fun k => (h k).1) (one251 C y) hh).trans ?_⟩
    exact Finset.sum_congr rfl fun k _ => (h k).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cost519
