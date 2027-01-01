import SK901End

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


open Finset Sensor WindowPrice
variable {D : Type} [Fintype D] {n : ℕ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000

def axis904 (i : D) (t : ℕ) : D → ℕ := fun j => if j = i then t else 0

theorem step904 (x : D → ℕ) (i : D) (t : ℕ) :
    degree901 (x + axis904 i t) = degree901 x + t := by
  simp only [degree901,Pi.add_apply,sum_add_distrib]
  simp [axis904]

omit [Fintype D] in
theorem back904 (x : D → ℕ) (i : D) {t : ℕ} (h : t ≤ x i) :
    x - axis904 i t + axis904 i t = x := by
  ext j
  by_cases e : j = i
  · subst j
    simp [axis904,h]
  simp [axis904,e]

theorem distance904 (x : D → ℕ) (i : D) {t : ℕ} (h : t ≤ x i) :
    degree901 (x - axis904 i t) + t = degree901 x := by
  rw [← step904,back904 x i h]

def last904 (i : D) (x : Simplex901 D n) : Shell901 D n :=
  ⟨x.val + axis904 i (n-degree901 x.val),by rw [step904,Nat.add_sub_of_le x.property]⟩

def along904 (i : D) (x : Shell901 D n) (t : Fin (x.val i+1)) : Simplex901 D n :=
  ⟨x.val - axis904 i t.val,by
    have h := distance904 x.val i (Nat.le_of_lt_succ t.isLt)
    rw [x.property] at h
    exact (Nat.le_add_right _ _).trans_eq h⟩

theorem alongLast904 (i : D) (x : Shell901 D n) (t : Fin (x.val i+1)) :
    last904 i (along904 i x t) = x := by
  have h := distance904 x.val i (Nat.le_of_lt_succ t.isLt)
  rw [x.property] at h
  apply Subtype.ext
  change x.val - axis904 i t.val + axis904 i (n - degree901 (x.val - axis904 i t.val)) = x.val
  rw [show n - degree901 (x.val - axis904 i t.val) = t.val by omega]
  exact back904 x.val i (Nat.le_of_lt_succ t.isLt)

def paths904 (i : D) (n : ℕ) :
    Simplex901 D n ≃ Σ x : Shell901 D n, Fin (x.val i+1) where
  toFun x := ⟨last904 i x,⟨n-degree901 x.val,by
    simp only [last904,Pi.add_apply,axis904,ite_true]
    omega⟩⟩
  invFun y := along904 i y.1 y.2
  left_inv x := by
    apply Subtype.ext
    ext j
    simp [along904,last904]
  right_inv y := by
    rcases y with ⟨x,t⟩
    refine Sigma.ext (alongLast904 i x t) ?_
    have h := distance904 x.val i (Nat.le_of_lt_succ t.isLt)
    rw [x.property] at h
    have hf {u v : ℕ} (a : Fin u) (b : Fin v) (e : u = v) (hv : a.val = b.val) : HEq a b := by
      subst v
      exact heq_of_eq (Fin.ext hv)
    apply hf
    · exact congrArg (fun z : Shell901 D n => z.val i + 1) (alongLast904 i x t)
    · change n - degree901 (x.val - axis904 i t.val) = t.val
      omega

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.axis904
#print axioms Erdos366.Skeleton.Neutral.step904
#print axioms Erdos366.Skeleton.Neutral.back904
#print axioms Erdos366.Skeleton.Neutral.distance904
#print axioms Erdos366.Skeleton.Neutral.last904
#print axioms Erdos366.Skeleton.Neutral.along904
#print axioms Erdos366.Skeleton.Neutral.alongLast904
#print axioms Erdos366.Skeleton.Neutral.paths904
