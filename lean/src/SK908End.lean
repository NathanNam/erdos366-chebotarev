import SK907End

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


open Finset
variable {D : Type} [Fintype D] {n : ℕ}
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000

def direction908 (z : D × Simplex901 D n) : D ⊕ D → ℝ :=
  Sum.elim (fun i => (if i = z.1 then 1 else 0) - (z.2.val i : ℝ))
    (fun i => -(z.2.val i : ℝ))

theorem recover908 : Function.Injective (direction908 (D:=D) (n:=n)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hx : x = y := by
    refine Subtype.ext (funext fun k => ?_)
    have hk := congrFun he (.inr k)
    simp only [direction908,Sum.elim_inr,neg_inj,Nat.cast_inj] at hk
    exact hk
  subst y
  have hi := congrFun he (.inl i)
  by_cases e : i = j
  · exact Prod.ext e rfl
  simp [direction908,e] at hi

def slope908 (a b : D → ℝ) (i : D) (x : D → ℕ) :=
  a i - ∑ k, (a k + b k) * (x k : ℝ)

theorem identity908 (w : D ⊕ D → ℝ) (z : D × Simplex901 D n) :
    ∑ i, w i * direction908 z i =
      slope908 (fun i => w (.inl i)) (fun i => w (.inr i)) z.1 z.2.val := by
  simp only [direction908,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sub,
    mul_ite,mul_one,mul_zero,sum_sub_distrib,mul_neg,sum_neg_distrib,slope908,add_mul,
    sum_add_distrib]
  rw [sum_ite_eq',ite_eq_left (mem_univ _)]
  ring

theorem slopes908 (D : Type) [Fintype D] (n : ℕ) :
    ∃ a b : D → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      Function.Injective (fun z : D × Simplex901 D n => slope908 a b z.1 z.2.val) := by
  obtain ⟨w,hw,he⟩ := weights907 (direction908 (D:=D) (n:=n)) recover908
  simp only [identity908] at he
  exact ⟨fun i => w (.inl i),fun i => w (.inr i),fun i => hw (.inl i),fun i => hw (.inr i),he⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.direction908
#print axioms Erdos366.Skeleton.Neutral.recover908
#print axioms Erdos366.Skeleton.Neutral.slope908
#print axioms Erdos366.Skeleton.Neutral.identity908
#print axioms Erdos366.Skeleton.Neutral.slopes908
