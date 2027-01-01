import SK701End
import SK695End
import B57Row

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


open Matrix Erdos366.Edge MvPolynomial
variable {R I D L : Type} [CommRing R] [Field L] [DecidableEq D] [Fintype D]
    (v : AbsoluteValue L ℝ) (hu : IsNonarchimedean v) (f : R →+* L)
    {b g c δ : ℝ} (hb : 0 < b) (w : I → ℝ) (z : I → L)
    (hz : ∀ i, v (z i) = Real.exp (-(w i / b)))
    (t : L) (ht : v (1-t) ≤ Real.exp (c/b))
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

theorem support715 (hg : 0 ≤ g) (hw : ∀ i, g ≤ w i)
    (p : MvPolynomial I R) (hp : constantCoeff p = 0) : Above w g p := by
  intro m hm
  have hn : m ≠ 0 := by
    intro he
    subst m
    exact (mem_support_iff.mp hm) hp
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hs : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have hh := weight_mono (fun j => hg.trans (hw j)) hs
  rw [weight_single] at hh
  exact (hw i).trans hh

include hu hb hz ht in
theorem offset715 (hg : 0 ≤ g) (hw : ∀ i, g ≤ w i)
    (p : MvPolynomial I R) (hp : constantCoeff p = 0) (hf : finite695 v f p b δ) :
    v ((1-t) * eval₂ f z p) ≤ Real.exp (-((g-(c+δ))/b)) :=
  shift694 v hu f hb w z hz p (support715 w hg hw p hp) hf _ ht

omit [Fintype D] in
include ht in
theorem inlet715 (l : D → ℝ) (B : Matrix D D R) (ho : Erdos366.Head.ordered l B)
    (hB : ∀ i j, v (f (B i j)) ≤ Real.exp (δ/b)) :
    tri701 v (Real.exp ((c+δ)/b)) (-l) (1 + (1-t) • B.map f) := by
  unfold tri701
  rw [add_sub_cancel_left]
  constructor
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,map_mul,add_div,Real.exp_add]
    exact mul_le_mul ht (hB i j) (v.nonneg _) (Real.exp_pos _).le
  intro i j h
  rw [Pi.neg_apply,Pi.neg_apply,neg_lt_neg_iff]
  apply ho
  intro he
  apply h
  rw [Matrix.smul_apply,Matrix.map_apply,he,map_zero,smul_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.support715
#print axioms Erdos366.Skeleton.Neutral.offset715
#print axioms Erdos366.Skeleton.Neutral.inlet715
