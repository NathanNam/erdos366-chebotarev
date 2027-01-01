import SK354Matrix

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 2000000
variable {I J K : Type} [Field K] [Fintype J]
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
variable {V : Type} [AddCommGroup V] [Module K V] [Fintype I]

theorem change362 (a : I → V) (z : J → V) (e : J ≃ I)
    (r : J → V →ₗ[K] K)
    (H : Matrix J I K) (hH : (H.submatrix id e).det ≠ 0)
    (hc : ∀ j, z j = ∑ i, H j i • a i)
    (h : genericDet a e r ≠ 0) :
    (Matrix.of fun i j => r j (z i)).det ≠ 0 := by
  have hm : H.submatrix id e * minor a e r =
      Matrix.of fun i j => r j (z i) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.of_apply,hc,map_sum]
    simp only [Matrix.submatrix_apply,id_eq,minor,Matrix.of_apply,map_smul,smul_eq_mul]
    exact Equiv.sum_comp e (fun l => H i l * r j (a l))
  rw [← hm,Matrix.det_mul]
  exact mul_ne_zero hH h

def mixMap362 (U : S → S → Prop) (w : S → S → ℕ) :
    (Coord n S → E) →ₗ[E] (Coord n S → E) where
  toFun := mix354 U w
  map_add' a b := by
    funext i
    cases i with
    | inl => rfl
    | inr t =>
      simp only [mix354,Sum.elim_inr,Pi.add_apply,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp [mul_add]
  map_smul' a v := by
    funext i
    cases i with
    | inl => rfl
    | inr t =>
      simp only [mix354,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      apply sum_congr rfl
      intro i _
      split <;> simp [mul_left_comm]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.change362
#print axioms Erdos366.Skeleton.Neutral.mixMap362
