import SK694End
import J57Scores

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


open Matrix Erdos366.Chain Erdos366.Edge MvPolynomial
variable {R I D L : Type} [CommRing R] [Field L] [Fintype D] [DecidableEq D]
    (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v) (f : R →+* L)
    {b : ℝ} (hb : 0 < b) (w : I → ℝ) (z : I → L)
    (hz : ∀ i, v (z i) = Real.exp (-(w i / b)))
    (t : L) {c δ : ℝ} (ht : v (1-t) ≤ Real.exp (c/b))
set_option maxHeartbeats 4800000

def finite695 (p : MvPolynomial I R) (b δ : ℝ) :=
  ∀ m ∈ p.support, v (f (p.coeff m)) ≤ Real.exp (δ/b)

def pass695 (e : D → I) (B : Triple D (MvPolynomial I R)) :=
  diagonal (z ∘ e) + (1-t) • B.A.map (eval₂ f z)

include hv hb hz ht in
theorem entries695 (l : Link I D) {ls : List (Link I D)}
    (B : Triple D (MvPolynomial I R)) (hl : Legal l ls B)
    (hw : ∀ j, 0 ≤ w j) (ho : ∀ k i, l.l k ≤ l.l i → w (l.e k) ≤ w (l.e i))
    {g : ℝ} (hg : c+δ < g) (hc : ∀ i, g ≤ w (l.e i))
    (hs : ∀ k i, l.l k < l.l i → w (l.e k) + g ≤ w (l.e i))
    (hF : ∀ i j, finite695 v f (B.A i j) b δ ∧ finite695 v f (B.P i j) b δ ∧
      finite695 v f (B.Q i j) b δ) :
    let q := w ∘ l.e
    let M := pass695 f z t l.e B
    (∀ i, v (M i i) = Real.exp (-(q i / b))) ∧
    ∀ i j,
    (i ≠ j → v (M i j) ≤ Real.exp (-((max (q i) (q j) - (c+δ))/b))) ∧
    v ((1-t) * eval₂ f z (B.P i j)) ≤ Real.exp (-((q i - (c+δ))/b)) ∧
    v ((1-t) * eval₂ f z (B.Q i j)) ≤ Real.exp (-((q i - (c+δ))/b)) := by
  intro q M
  constructor
  · intro i
    have ha := shift694 v hv f hb w z hz (B.A i i)
      (diagonal_weight hw ho hc hs (hl i i).1.1) (hF i i).1 (1-t) ht
    have hlt : v ((1-t) * eval₂ f z (B.A i i)) < v (z (l.e i)) := by
      rw [hz]
      refine ha.trans_lt ?_
      rw [Real.exp_lt_exp,neg_lt_neg_iff]
      exact (div_lt_div_iff_of_pos_right hb).mpr (by linarith)
    simp only [M,pass695,Matrix.add_apply,diagonal_apply_eq,Function.comp_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
    exact (hv.add_eq_left_of_lt v.map_neg hlt).trans (hz _)
  · intro i j
    refine ⟨?_,shift694 v hv f hb w z hz _ (local_weight hw ho (hl i j).2.1.1)
      (hF i j).2.1 _ ht,shift694 v hv f hb w z hz _ (local_weight hw ho (hl i j).2.2.1)
      (hF i j).2.2 _ ht⟩
    intro h
    simp only [M,pass695,Matrix.add_apply,diagonal_apply_ne _ h,zero_add,
      Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
    exact shift694 v hv f hb w z hz _ (trans_weight hw ho (hl i j).1.1) (hF i j).1 _ ht

theorem factor695 {c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (h : v t ≤ Real.exp (c/b))
    (hu : IsNonarchimedean v) : v (1-t) ≤ Real.exp (c/b) := by
  rw [sub_eq_add_neg]
  apply (hu _ _).trans
  rw [map_one,v.map_neg]
  exact max_le (Real.one_le_exp_iff.mpr (div_nonneg hc hb.le)) h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.finite695
#print axioms Erdos366.Skeleton.Neutral.pass695
#print axioms Erdos366.Skeleton.Neutral.entries695
#print axioms Erdos366.Skeleton.Neutral.factor695
