import SK1052End
import SK709End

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
    {bs : List (Link I D)} {ps : Program I D R}
set_option maxHeartbeats 1150000
set_option maxRecDepth 35000

def mix1053 {n : ℕ} (h : ps.length = n) (j : Fin n) :=
  let a := part709 ps h j
  pass695 f z t a.1 a.2

def feeds1053 {n : ℕ} (h : ps.length = n) (j : Fin n) (i : D) : D ⊕ D → L :=
  let a := part709 ps h j
  Sum.elim (feed709 f z t a.2.P i) (feed709 f z t a.2.Q i)

theorem prices1053 {e : D → I} (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (w : Fin (bs.length+1) → D → ℝ) (v : AbsoluteValue L ℝ)
    {b c r : ℝ} (hpos : 0 < b) (hw : ∀ k i, r + c ≤ w k i)
    (h : List.Forall₂ (step698 v f b c (labeled1052 hb w) z t) bs ps)
    (j : Fin bs.length) :
    let ht := h.length_eq.symm
    (∀ i k, v (mix1053 f z t ht j i k) ≤ Real.exp (-(safe936 (w j.succ) c i k / b))) ∧
    ∀ i s, v (feeds1053 f z t ht j i s) ≤ Real.exp (-(r/b)) := by
  intro ht
  have hs : step698 v f b c (labeled1052 hb w) z t (bs.get j) (part709 ps ht j) :=
    h.get j.isLt (by rw [← h.length_eq]; exact j.isLt)
  have hm (i : D) : Real.exp (-((labeled1052 hb w ((bs.get j).e i)-c)/b)) ≤ Real.exp (-(r/b)) := by
    rw [successor1052]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (le_sub_iff_add_le.mpr (hw j.succ i)) hpos.le))
  constructor
  · intro i k
    unfold safe936
    split
    · subst k
      have h' := hs.2.1 i
      simp only [Function.comp_apply,successor1052] at h'
      exact h'.le
    · have h' := (hs.2.2 i k).1 ‹i ≠ k›
      simp only [Function.comp_apply,successor1052] at h'
      exact h'
  · intro i s
    cases s with
    | inl k => exact (hs.2.2 i k).2.1.trans (hm i)
    | inr k => exact (hs.2.2 i k).2.2.trans (hm i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mix1053
#print axioms Erdos366.Skeleton.Neutral.feeds1053
#print axioms Erdos366.Skeleton.Neutral.prices1053
