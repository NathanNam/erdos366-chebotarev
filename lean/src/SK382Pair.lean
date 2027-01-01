import SK381End
import SK333End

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


open Gauss PowerPrice Finset

structure Data382 (A : Type) [CommRing A] (N : ℕ) where
  c : Fin N → A
  C : Fin N → A
  H : Fin N → A
  B : Fin N → A
  r : Fin (N+1) → Aˣ
  s : Fin (N+1) → Aˣ
  t : Fin N → Aˣ

def line382 {A : Type} (w : Raw337 A) : Fin 2 → A := ![w.u,w.v]
def matrix382 {A : Type} [Zero A] (v : A) : Matrix (Fin 2) (Fin 2) A := !![0,v;v,0]

variable {K X J F L : Type} [Field K] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    [CommRing L] (φ : MvPolynomial (Var (P.Assign b) P.Term) F →+* L)

def pair382 (m : ℕ) (D : L) (x : P.Assign b) (U : Data382 L N) : Raw337 L :=
  final381 m D U.c U.C U.H U.B (local333 P b R φ x 0) (local333 P b R φ x 1)
    (edge333 P b φ 0) (edge333 P b φ 1) U.r U.s U.t

theorem wire382 (m : ℕ) (D : L) (x : P.Assign b) (U : Data382 L N) (i : Fin 2) :
    1-D ∣ line382 (pair382 P b R φ m D x U) i - φ (bind290 (route290 P b) (signal250 R x i)) := by
  rw [signal333]
  have h := anchor381 m D U.c U.C U.H U.B (local333 P b R φ x 0) (local333 P b R φ x 1)
    (edge333 P b φ 0) (edge333 P b φ 1) U.r U.s U.t
  fin_cases i
  · exact h.1
  · exact h.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Data382
#print axioms Erdos366.Skeleton.Neutral.line382
#print axioms Erdos366.Skeleton.Neutral.matrix382
#print axioms Erdos366.Skeleton.Neutral.pair382
#print axioms Erdos366.Skeleton.Neutral.wire382
