import SK703End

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


open Matrix Finset
variable {L D : Type} [Field L] [DecidableEq D] [Fintype D]
    (v : AbsoluteValue L ℝ) {b c g : ℝ} (hb : 0 < b) (hu : IsNonarchimedean v)
    (hc : 0 ≤ c) (hg : 2*c < g)
    (l w : D → ℝ) (hi : Function.Injective l)
    (hw : ∀ i k, l i < l k → w i + g ≤ w k)
set_option maxHeartbeats 9500000
set_option maxRecDepth 16000

def active704 (s : Finset D) (M : Matrix D D L) : Prop :=
  ∀ i j, i ≠ j → M i j ≠ 0 → i ∈ s ∧ j ∈ s

omit [Fintype D] in
theorem erase704 {s : Finset D} {M : Matrix D D L} (p : D) (h : active704 s M) :
    active704 (s.erase p) (reduce700 M p) := by
  intro i j hij hn
  rw [reduce700] at hn
  by_cases he : i = p ∨ j = p
  · simp [he,hij] at hn
  have hi := (not_or.mp he).1
  have hj := (not_or.mp he).2
  rw [ite_eq_right he] at hn
  suffices hh : i ∈ s ∧ j ∈ s from ⟨mem_erase.mpr ⟨hi,hh.1⟩,mem_erase.mpr ⟨hj,hh.2⟩⟩
  by_cases hz : M i j = 0
  · have h₁ : M i p ≠ 0 := fun h₀ => hn (by rw [hz,h₀,zero_div,zero_mul,sub_zero])
    have h₂ : M p j ≠ 0 := fun h₀ => hn (by rw [hz,h₀,mul_zero,sub_zero])
    exact ⟨(h i p hi h₁).1,(h p j (Ne.symm hj) h₂).2⟩
  exact h i j hij hz

local notation "r₀" => Real.exp (-((g-c)/b))

include hb hu hc hg hi hw in
theorem ldu704 (M : Matrix D D L) (hM : scores700 v b c w M) :
    ∃ (A B U V : Matrix D D L) (q : D → L),
      pair703 v r₀ (-l) A B ∧ pair703 v r₀ l U V ∧
      (∀ i, v (q i) = Real.exp (-(w i / b))) ∧ M = A * diagonal q * U := by
  have hr : 0 ≤ r₀ := (Real.exp_pos _).le
  have hr' : r₀ ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (by linarith only [hc,hg]) hb.le))
  suffices H : ∀ s : Finset D, ∀ X : Matrix D D L, active704 s X → scores700 v b c w X →
      ∃ (A B U V : Matrix D D L) (q : D → L),
        pair703 v r₀ (-l) A B ∧ pair703 v r₀ l U V ∧
        (∀ i, v (q i) = Real.exp (-(w i / b))) ∧ X = A * diagonal q * U from
    H univ M (fun i j _ _ => ⟨mem_univ i,mem_univ j⟩) hM
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro X hX hS
    by_cases h : s.Nonempty
    · obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image s l h
      have ho (i : D) (hne : i ≠ p) (he : X i p ≠ 0 ∨ X p i ≠ 0) : l p < l i := by
        have hm : i ∈ s := he.elim (fun h => (hX i p hne h).1) (fun h => (hX p i hne.symm h).2)
        exact lt_of_le_of_ne (hmin i hm) (fun ht => hne (hi ht.symm))
      obtain ⟨hS',hR⟩ := pivot700 v hb hu hc hg w X p hS
        (fun i h₁ h₂ => hw _ _ (ho i h₁ h₂))
      obtain ⟨hL,hU⟩ := factors703 v l X p hr ho hR
      obtain ⟨A,B,U,V,q,hA,hB,hq,he⟩ :=
        ih (s.erase p) (erase_ssubset hp) (reduce700 X p) (erase704 p hX) hS'
      refine ⟨_,_,_,_,q,mul703 v hr hr' (-l) hu hL hA,mul703 v hr hr' l hu hB hU,hq,?_⟩
      have hn : X p p ≠ 0 := by
        intro hz
        have hd := hS.1 p
        rw [hz,map_zero] at hd
        exact (Real.exp_pos _).ne hd
      calc
        X = _ := rebuild702 X p hn
        _ = _ := by rw [he]; simp only [mul_assoc]
    · refine ⟨1,1,1,1,fun i => X i i,base703 v hr (-l),base703 v hr l,hS.1,?_⟩
      rw [one_mul,mul_one]
      ext i j
      by_cases he : i = j
      · subst j; rw [diagonal_apply_eq]
      rw [diagonal_apply_ne _ he]
      by_contra hn
      exact h ⟨i,(hX i j he hn).1⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.active704
#print axioms Erdos366.Skeleton.Neutral.erase704
#print axioms Erdos366.Skeleton.Neutral.ldu704
