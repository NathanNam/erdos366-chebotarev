import SK1526Arithmetic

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


open Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.SameGate (Separate level)
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Transcendence.Tensor Erdos366.CascadeGate Erdos366.BaseChange
set_option maxHeartbeats 3400000
set_option maxRecDepth 13000

variable {β : Type}

structure Forest1526 (d : β → ℕ) (I : Finset β) (n : β → ℕ) (t : β → Tree β Unit) : Prop where
  sum : ∑ i ∈ I, ((2:ℝ)^n i)⁻¹ = 1
  sep : ∀ i ∈ I, Separate (t i)
  dis : ∀ i ∈ I, ∀ j ∈ I, ∀ x, occurs x (t i) → occurs x (t j) → i = j
  all : ∀ x, ∃ i ∈ I, occurs x (t i)
  exactLevel : ∀ i ∈ I, ∀ x, occurs x (t i) → n i + level (t i) x = d x

variable (f : β → ℕ) (I : Finset β) (n : β → ℕ) (t : β → Tree β Unit)

theorem fold1526 (H : Forest1526 f I n t) (i j : β) (hi : i ∈ I) (hj : j ∈ I)
    (ne : i ≠ j) (pos : 0 < n i) (eq : n j = n i) :
    Forest1526 f (I.erase j) (fun l => if l = i then n i - 1 else n l)
      (fun l => if l = i then .node ambient () (t i) (t j) else t l) := by
  have diff (x : β) (p : occurs x (t i)) (q : occurs x (t j)) : False :=
    ne (H.dis i hi j hj x p q)
  have mem := Finset.mem_erase.mpr ⟨ne,hi⟩
  refine ⟨reduce1526 I n i j hi hj ne pos eq H.sum,?_,?_,?_,?_⟩
  · intro l hl
    split
    · exact ⟨H.sep i hi,H.sep j hj,diff⟩
    · exact H.sep l (Finset.mem_erase.mp hl).2
  · intro l hl m hm x a b
    obtain ⟨lj,hl⟩ := Finset.mem_erase.mp hl
    obtain ⟨mj,hm⟩ := Finset.mem_erase.mp hm
    by_cases li : l = i
    · subst l
      by_cases mi : m = i
      · exact mi.symm
      rw [ite_eq_left rfl,occurs] at a
      rw [ite_eq_right mi] at b
      exact a.elim (fun p => H.dis i hi m hm x p b)
        (fun q => (mj (H.dis m hm j hj x b q)).elim)
    · rw [ite_eq_right li] at a
      by_cases mi : m = i
      · subst m
        rw [ite_eq_left rfl,occurs] at b
        exact b.elim (H.dis l hl i hi x a)
          (fun q => (lj (H.dis l hl j hj x a q)).elim)
      · rw [ite_eq_right mi] at b
        exact H.dis l hl m hm x a b
  · intro x
    obtain ⟨l,hl,a⟩ := H.all x
    by_cases li : l = i
    · subst l
      exact ⟨i,mem,by rw [ite_eq_left rfl,occurs]; exact .inl a⟩
    by_cases lj : l = j
    · subst l
      exact ⟨i,mem,by rw [ite_eq_left rfl,occurs]; exact .inr a⟩
    exact ⟨l,Finset.mem_erase.mpr ⟨lj,hl⟩,by rw [ite_eq_right li]; exact a⟩
  · intro l hl x hx
    by_cases li : l = i
    · subst l
      rw [ite_eq_left rfl,occurs] at hx
      rw [ite_eq_left rfl,ite_eq_left rfl,level]
      rcases hx with a|b
      · rw [ite_eq_left a]
        have := H.exactLevel i hi x a
        omega
      · rw [ite_eq_right (fun p => diff x p b)]
        have := H.exactLevel j hj x b
        omega
    · rw [ite_eq_right li] at hx
      rw [ite_eq_right li,ite_eq_right li]
      exact H.exactLevel l (Finset.mem_erase.mp hl).2 x hx

theorem merge1526 (H : Forest1526 f I n t) :
    ∃ u : Tree β Unit, Separate u ∧ (∀ x, occurs x u) ∧ level u = f := by
  induction I using Finset.strongInductionOn generalizing n t with
  | _ I ih =>
    by_cases many : 1 < I.card
    · obtain ⟨i,hi,j,hj,ne,pos,eq,_⟩ := deepest1526 I n many H.sum
      exact ih (I.erase j) (Finset.erase_ssubset hj) _ _ (fold1526 f I n t H i j hi hj ne pos eq)
    have notempty : I.Nonempty := by
      by_contra h
      have v := H.sum
      simp [Finset.not_nonempty_iff_eq_empty.mp h] at v
    have card : I.card = 1 := by have := Finset.card_pos.mpr notempty; omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp card
    have zero : n i = 0 := by
      have h := clear1526 {i} n (n i) (by simp) H.sum
      simp only [Finset.sum_singleton,Nat.sub_self,pow_zero] at h
      by_contra hn
      have dvd : 2 ∣ (2:ℕ)^n i := dvd_pow_self _ hn
      omega
    have occ (x : β) : occurs x (t i) := by
      simpa only [Finset.mem_singleton,exists_eq_left] using H.all x
    refine ⟨t i,H.sep i (Finset.mem_singleton_self _),occ,funext fun x => ?_⟩
    simpa only [zero,zero_add] using H.exactLevel i (Finset.mem_singleton_self _) x (occ x)

omit [IsGalois ℚ E] in
theorem tree1526 :
    ∃ u : Tree L Unit, Separate u ∧ (∀ x, occurs x u) ∧ level u = d.depth := by
  apply merge1526 d.depth Finset.univ d.depth (fun l => .leaf ambient l)
  refine ⟨d.kraft,fun _ _ => True.intro,?_,fun x => ⟨x,Finset.mem_univ _,rfl⟩,?_⟩
  · intro i _ j _ x hi hj
    exact (show i = x from hi).trans (show j = x from hj).symm
  · intro i _ x hx
    change i = x at hx
    rw [hx,level,Nat.add_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Forest1526
#print axioms Erdos366.Skeleton.Neutral.fold1526
#print axioms Erdos366.Skeleton.Neutral.merge1526
#print axioms Erdos366.Skeleton.Neutral.tree1526
