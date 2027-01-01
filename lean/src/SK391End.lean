import SK391Uniform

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
variable {K X J F L : Type} [Field K] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    [CommRing L] (φ : MvPolynomial (Var (P.Assign b) P.Term) F →+* L)

theorem shared391 (m : ℕ) (D : L) (x y : P.Assign b) (U V : Data382 L N)
    (hc : U.c = V.c) (hd : U.C = V.C) (hr : U.r = V.r)
    (hs : U.s = V.s) (ht : U.t = V.t) :
    (pair382 P b R φ m D x U).x = (pair382 P b R φ m D y V).x := by
  unfold pair382
  rw [hc,hd,hr,hs,ht]
  exact final391 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem oneMatrix391 (m : ℕ) (D : L) (U : P.Assign b → Data382 L N) (x₀ : P.Assign b)
    (hc : ∀ x, (U x).c = (U x₀).c) (hd : ∀ x, (U x).C = (U x₀).C)
    (hr : ∀ x, (U x).r = (U x₀).r) (hs : ∀ x, (U x).s = (U x₀).s)
    (ht : ∀ x, (U x).t = (U x₀).t) :
    ∃ W : Matrix (Fin 2) (Fin 2) L, ∀ x,
      (1-D) • matrix382 (pair382 P b R φ m D x (U x)).x = W := by
  refine ⟨(1-D) • matrix382 (pair382 P b R φ m D x₀ (U x₀)).x,fun x => ?_⟩
  rw [shared391 P b R φ m D x x₀ (U x) (U x₀) (hc x) (hd x) (hr x) (hs x) (ht x)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shared391
#print axioms Erdos366.Skeleton.Neutral.oneMatrix391
