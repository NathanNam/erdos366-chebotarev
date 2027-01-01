import SK516End
import SK391End
import SK279End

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


open PowerPrice Gauss
variable {K X J F L I : Type} [Field K] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2 × I) N) (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    [CommRing L] (φ : MvPolynomial (Var (P.Assign b) P.Term) F →+* L)

theorem shared518 (m : ℕ) (D : L) (x y : P.Assign b) (k : I) (U V : Data382 L N)
    (hc : U.c = V.c) (hd : U.C = V.C) (hr : U.r = V.r)
    (hs : U.s = V.s) (ht : U.t = V.t) :
    (pair516 P b R φ m D x k U).x = (pair516 P b R φ m D y k V).x := by
  unfold pair516
  rw [hc,hd,hr,hs,ht]
  exact final391 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

variable [DecidableEq I]

theorem matrix518 (m : ℕ) (D : L) (x₀ x : P.Assign b) (U : P.Assign b → I → Data382 L N)
    (hc : ∀ k, (U x k).c = (U x₀ k).c) (hd : ∀ k, (U x k).C = (U x₀ k).C)
    (hr : ∀ k, (U x k).r = (U x₀ k).r) (hs : ∀ k, (U x k).s = (U x₀ k).s)
    (ht : ∀ k, (U x k).t = (U x₀ k).t) :
    let z := fun y k => pair516 P b R φ m D y k (U y k)
    (1-D) • Matrix.blockDiagonal (fun k => matrix382 (z x₀ k).x) =
      (1-D) • Matrix.blockDiagonal (fun k => matrix382 (z x k).x) := by
  intro z
  have he (k : I) : (z x k).x = (z x₀ k).x :=
    shared518 P b R φ m D x x₀ k (U x k) (U x₀ k) (hc k) (hd k) (hr k) (hs k) (ht k)
  simp_rw [he]

theorem entries518 (c : I → L) (D : L) {B : Type} [CommRing B] (σ : L →+* B) :
    ((1-D) • Matrix.blockDiagonal (fun k => matrix382 (c k))).map σ =
      Matrix.blockDiagonal (fun k => matrix382 ((1-σ D)*σ (c k))) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  by_cases h : k = l
  · subst l
    rw [Matrix.blockDiagonal_apply_eq,Matrix.blockDiagonal_apply_eq]
    fin_cases i <;> fin_cases j <;> simp [matrix382]
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ h, Matrix.blockDiagonal_apply_ne _ _ _ h]
    simp

theorem scale518 (c : I → L) (D : L) (σ : L →+* ℂ) (C : Fin 2 × I → ℝ) :
    two251 C (((1-D) • Matrix.blockDiagonal (fun k => matrix382 (c k))).map σ) =
      Matrix.blockDiagonal (fun k => matrix382 (vertex279 C c σ (σ D) k)) := by
  refine Eq.trans (congrArg (two251 C) ?_) (block279 C c σ (σ D))
  unfold matrix382
  ext i j
  simp [Matrix.map_apply,Matrix.smul_apply]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shared518
#print axioms Erdos366.Skeleton.Neutral.matrix518
#print axioms Erdos366.Skeleton.Neutral.entries518
#print axioms Erdos366.Skeleton.Neutral.scale518
