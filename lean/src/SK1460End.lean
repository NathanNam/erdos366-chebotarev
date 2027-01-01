import SK1459End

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


open Finset Erdos366.Register
variable {D C : Type} [Fintype D] {k : C → ℕ}
    (σ : (Σ c, Fin (k c)) ≃ D) (p : D → ℝ)

theorem rank1460 (r : D → ℕ) :
    ∃ l : D → ℝ, Function.Injective l ∧
      (∀ i j, p j < p i → l i < l j) ∧
      ∀ i j, l i < l j → p j < p i ∨ (p j = p i ∧ r i ≤ r j) := by
  let t : D → ℝ ×ₗ ℕ ×ₗ Fin (Fintype.card D) :=
    fun i => toLex (-p i,toLex (r i,Fintype.equivFin D i))
  have hi : Function.Injective t := by
    intro i j he
    exact (Fintype.equivFin D).injective (congrArg (fun z => (ofLex (ofLex z).2).2) he)
  let _ : LinearOrder D := LinearOrder.lift' t hi
  let e := (Fintype.orderIsoFinOfCardEq D rfl).symm
  refine ⟨fun i => ((e i).val : ℝ),?_,?_,?_⟩
  · intro i j h
    exact e.injective (Fin.ext (Nat.cast_injective (R:=ℝ) h))
  · intro i j h
    have hx : e i < e j := by
      apply e.strictMono
      change t i < t j
      exact Prod.Lex.lt_iff.mpr (Or.inl (neg_lt_neg h))
    exact Nat.cast_lt.mpr hx
  · intro i j h
    have he : e i < e j := Fin.lt_def.mpr (Nat.cast_lt.mp h)
    have ht : t i < t j := e.lt_iff_lt.mp he
    rcases Prod.Lex.lt_iff.mp ht with hu|⟨hu,hv⟩
    · exact Or.inl (neg_lt_neg_iff.mp hu)
    right
    refine ⟨(neg_injective hu).symm,?_⟩
    rcases Prod.Lex.lt_iff.mp hv with hw|⟨hw,_⟩
    · exact le_of_lt hw
    exact le_of_eq hw

theorem keys1460 :
    ∃ l : D → ℝ, Function.Injective l ∧ (∀ i j, p j < p i → l i < l j) ∧
      ∀ c (i j : Fin (k c)), l (σ ⟨c,i⟩) < l (σ ⟨c,j⟩) →
        p (σ ⟨c,j⟩) < p (σ ⟨c,i⟩) ∨ (p (σ ⟨c,j⟩) = p (σ ⟨c,i⟩) ∧ i < j) := by
  obtain ⟨l,hi,hp,ht⟩ := rank1460 p (fun d => (σ.symm d).2.val)
  refine ⟨l,hi,hp,fun c i j h => ?_⟩
  rcases ht _ _ h with he|⟨he,hij⟩
  · exact Or.inl he
  have hσ (a : Σ c, Fin (k c)) : (σ.symm (σ a)).2.val = a.2.val :=
    congrArg (fun b => b.2.val) (σ.symm_apply_apply a)
  change (σ.symm (σ ⟨c,i⟩)).2.val ≤ (σ.symm (σ ⟨c,j⟩)).2.val at hij
  rw [hσ,hσ] at hij
  exact Or.inr ⟨he,lt_of_le_of_ne (Fin.le_def.mpr hij) (by intro e; subst j; exact (lt_irrefl _) h)⟩

open Erdos366.Noise
variable {X I : Type} [Fintype X] [Fintype C] [DecidableEq C] [DecidableEq D]

theorem join1460 (q : D → ℝ) (e : D → I) (x : X → D → ℂ)
    (s : ∀ c, Spacing.Data (k c)) (hk : ∀ c, 0 < k c) (f : C → X → ℂ)
    (hp : ∀ c i, p (σ ⟨c,i⟩) = (s c).p i) (hq : ∀ c i, q (σ ⟨c,i⟩) = (s c).q i)
    (hx : ∀ c a i, x a (σ ⟨c,i⟩) = (s c).x (f c a) i)
    {Z H : ℝ} (hz : 0 < Z) (hh : ∀ c, (k c:ℝ)-1 ≤ H) :
    ∃ l g : D → ℝ, Function.Injective l ∧ Function.Injective g ∧
      (∀ i j, p j < p i → l i < l j) ∧ (∀ i j, q j < q i → g i < g j) ∧
      feasible918 e l g p q x (∑ c, (interaction802 (s c) +
        (s c).r/2 * slope1458 H Z (rmean fun a => ‖f c a‖^2))) := by
  obtain ⟨l,li,lp,lt⟩ := keys1460 σ p
  obtain ⟨g,gi,gq,gt⟩ := keys1460 σ q
  refine ⟨l,g,li,gi,lp,gq,sigma918 e l g p q x σ gi _ fun c => ?_⟩
  simp only [hp,hq,hx]
  refine tied1459 (s c) _ _ _ (hk c) ?_ ?_ ?_ (hh c) hz (f c)
  · intro i j he
    exact eq_of_heq (Sigma.mk.inj (σ.injective (gi he))).2
  · intro i j he
    simpa only [hp] using lt c i j he
  · intro i j he
    simpa only [hq] using gt c i j he


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rank1460
#print axioms Erdos366.Skeleton.Neutral.keys1460
#print axioms Erdos366.Skeleton.Neutral.join1460
