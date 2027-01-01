import SK1056End
import SK712End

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


open Matrix Erdos366.Chain MvPolynomial
variable {I D L R : Type} [Field L] [CommRing R] [DecidableEq D] [Fintype D]
    (f : R →+* L) (z : I → L) (t : L)
    {N : ℕ} {ps : Program I D R}
set_option maxHeartbeats 1150000
set_option maxRecDepth 35000

def backward1057 (x : Fin N → D → L) (k : ℕ) : D → L :=
  if h : k < N then x (Fin.rev ⟨k,h⟩) else 0

omit [Fintype D] [DecidableEq D] in
theorem index1057 (x : Fin N → D → L) (k : Fin N) :
    backward1057 x k.rev.val = x k := by
  rw [backward1057,dite_eq_left k.rev.isLt]
  exact congrArg x (Fin.rev_rev k)

theorem recur1057 (hl : ps.length = N) (x y : Fin N → D → L) (u : D → L)
    (k : Fin N) (i : D) :
    let W := suffix674 f z t (backward1057 x) (backward1057 y) u ps
    W k.castSucc.val i = (x k i +
      ∑ s, feeds1053 f z t hl k i s * Sum.elim (x k) (y k) s) +
      ∑ a, mix1053 f z t hl k i a * W k.succ.val a := by
  intro W
  have he := congrFun (exact712 f z t (backward1057 x) (backward1057 y) u ps hl k) i
  rw [index1057,index1057] at he
  rw [Fintype.sum_sum_type]
  exact he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.backward1057
#print axioms Erdos366.Skeleton.Neutral.index1057
#print axioms Erdos366.Skeleton.Neutral.recur1057
