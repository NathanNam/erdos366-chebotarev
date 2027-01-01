import SK1543Sweep
import SK1584End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 615000
set_option maxRecDepth 9800
omit [IsGalois ℚ E]

variable {I : Type} [Fintype I] (r : Readings E I G) (ρ : I ≃ Fin (Fintype.card I))

theorem product1656 {J : Type} [PartialOrder J] (k : Fin r.A → J)
    (hk : Function.Injective k) (hf : ∀ a b, k a ≤ k b → r.floor b ≤ r.floor a) :
    ∃ o : cells229 r I ≃ Fin (Fintype.card (cells229 r I)),
      (∀ x y, (k x.1.1,ρ x.1.2) < (k y.1.1,ρ y.1.2) → o x < o y) ∧
      (∀ H b : ℝ, Antitone (fun z => r.floor (o.symm z).1.1 + H/2 + b)) ∧
      (∀ α i j a b, ρ i < ρ j → o ((α,i),a) < o ((α,j),b)) ∧
      ∀ α i j a, o ((α,i),a) < o ((α,j),a) ↔ ρ i < ρ j := by
  let f : Fin r.A × I → J × Fin (Fintype.card I) := fun z => (k z.1,ρ z.2)
  have hi : Function.Injective f := by
    intro x y he
    exact Prod.ext (hk (congrArg Prod.fst he)) (ρ.injective (congrArg Prod.snd he))
  obtain ⟨o,ho,ha⟩ := batchOrder229 f hi (batch G) (fun x => r.floor x.1)
    (fun x y h => hf _ _ (show k x.1 ≤ k y.1 ∧ ρ x.2 ≤ ρ y.2 from h).1)
  have hletter (α : Fin r.A) (i j : I) (a b : Fin (batch G)) (h : ρ i < ρ j) :
      o ((α,i),a) < o ((α,j),b) :=
    ho _ _ ⟨⟨le_rfl,h.le⟩, fun he => h.not_ge he.2⟩
  refine ⟨o,ho,?_,hletter,?_⟩
  · intro H b x y h
    exact add_le_add (add_le_add (ha h) le_rfl) le_rfl
  · intro α i j a
    refine ⟨fun h => ?_,hletter α i j a a⟩
    by_contra! hn
    rcases hn.eq_or_lt with he|hl
    · have e := ρ.injective he
      subst j
      exact lt_irrefl _ h
    exact h.not_ge (hletter α j i a a hl).le

theorem order1656 :
    ∃ o : cells229 r I ≃ Fin (Fintype.card (cells229 r I)),
      (∀ H b : ℝ, Antitone (fun z => r.floor (o.symm z).1.1 + H/2 + b)) ∧
      (∀ α i j a b, ρ i < ρ j → o ((α,i),a) < o ((α,j),b)) ∧
      ∀ α i j a, o ((α,i),a) < o ((α,j),a) ↔ ρ i < ρ j := by
  let k := fun i : Fin r.A => (-r.floor i,i)
  obtain ⟨o,_,h⟩ := product1656 r ρ k
    (fun _ _ he => congrArg Prod.snd he) (fun x y h => neg_le_neg_iff.mp (show -r.floor x ≤ -r.floor y ∧ x ≤ y from h).1)
  exact ⟨o,h⟩

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W)

def key1656 (α : Fin q.p.A) : Fin (G-1) → Fin (Count d) :=
  (reserveOrder187 d).symm ∘ q.word α

theorem array1656 (f : I → Alphabet d) :
    let u := restrictTo d q.p f
    let k := key1656 d p₀ t q
    ∃ o : cells229 u I ≃ Fin (Fintype.card (cells229 u I)),
      (∀ x y, (k x.1.1,ρ x.1.2) < (k y.1.1,ρ y.1.2) → o x < o y) ∧
      (∀ H b : ℝ, Antitone (fun z => u.floor (o.symm z).1.1 + H/2 + b)) ∧
      (∀ α i j a b, ρ i < ρ j → o ((α,i),a) < o ((α,j),b)) ∧
      ∀ α i j a, o ((α,i),a) < o ((α,j),a) ↔ ρ i < ρ j := by
  intro u k
  refine product1656 u ρ k ?_ ?_
  · intro α β h
    apply q.word.injective
    funext i
    exact (reserveOrder187 d).symm.injective (congrFun h i)
  · change ∀ α β : Fin q.p.A, k α ≤ k β → q.p.floor β ≤ q.p.floor α
    intro α β h
    rw [q.top,q.top]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    unfold levels1497Wide
    rcases pastCases1497 (0 : Alphabet d → ℝ)
      (fun z : Move1493Wide d G cap => z.h ∘ (reserveOrder187 d).symm) t i.val with e|⟨z,e⟩
    · rw [e]
      exact le_rfl
    · rw [e]
      exact z.order (h i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product1656
#print axioms Erdos366.Skeleton.Neutral.order1656
#print axioms Erdos366.Skeleton.Neutral.key1656
#print axioms Erdos366.Skeleton.Neutral.array1656
