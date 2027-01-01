import SK183ScalarRun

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


open Global366.SymStep

section
variable {K : Type} [Field K]

/-- Matrix of all monomials of the independent pair after a common scalar. -/
def lift199 (n : ℕ) (z : K) (T : Quad K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  z • powerMatrix n T.a T.b T.c T.d

theorem liftEntry199 (z : K) (T : Quad K) (i j : Fin (n+1)) :
    lift199 n z T i j = z * entry n i.val j.val T.a T.b T.c T.d := rfl

theorem liftFree199 (n : ℕ) {z : K} {T : Quad K} (hz : z ≠ 0) (ht : T.det ≠ 0) :
    LinearIndependent K (fun i => lift199 n z T i) := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [lift199,Matrix.det_smul,powerMatrix_det]
  exact mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ ht)

def liftBasis199 (n : ℕ) {z : K} {T : Quad K} (hz : z ≠ 0) (ht : T.det ≠ 0) :
    Module.Basis (Fin (n+1)) K (Fin (n+1) → K) :=
  basisOfLinearIndependentOfCardEqFinrank (liftFree199 n hz ht) (by simp)

theorem liftBasisValue199 {z : K} {T : Quad K} (hz : z ≠ 0) (ht : T.det ≠ 0)
    (i : Fin (n+1)) :
    liftBasis199 n hz ht i = lift199 n z T i := by
  simp [liftBasis199]

def compose199 (P Q : Quad K) : Quad K :=
  ⟨P.a*Q.a + P.b*Q.c, P.a*Q.b + P.b*Q.d, P.c*Q.a + P.d*Q.c, P.c*Q.b + P.d*Q.d⟩

theorem liftSum199 (i j : Fin (n+1)) (z : K) (P Q : Quad K) :
    lift199 n z (compose199 P Q) i j =
    ∑ l, lift199 n z P i l * entry n l.val j.val Q.a Q.b Q.c Q.d := by
  unfold lift199
  dsimp only [compose199]
  rw [← powerMatrix_mul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

def mapFour199 {F : Type} [Field F] (a : K →+* F) (P : Quad K) : Quad F :=
  ⟨a P.a, a P.b, a P.c, a P.d⟩

theorem liftMap199 {F : Type} [Field F] (a : K →+* F)
    (i j : Fin (n+1)) (z : K) (T : Quad K) :
    a (lift199 n z T i j) = lift199 n (a z) (mapFour199 a T) i j := by
  rw [liftEntry199,map_mul,entry_map]
  rfl
end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift199
#print axioms Erdos366.Skeleton.Neutral.liftEntry199
#print axioms Erdos366.Skeleton.Neutral.liftFree199
#print axioms Erdos366.Skeleton.Neutral.liftBasis199
#print axioms Erdos366.Skeleton.Neutral.liftBasisValue199
#print axioms Erdos366.Skeleton.Neutral.compose199
#print axioms Erdos366.Skeleton.Neutral.liftSum199
#print axioms Erdos366.Skeleton.Neutral.mapFour199
#print axioms Erdos366.Skeleton.Neutral.liftMap199
