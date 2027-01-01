import SK371Peaks
import SK371Rank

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
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Finset Interlace Station Submodule
open Census.Pivot Grade
variable {K I J : Type} [Field K] {k v : ℕ}
variable [Fintype I] [Fintype J]
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {q : Incoming I J k → ℕ} {b : I → ℕ} {a : Coord n J → ℕ}
  {o : Coord n (Remaining I J k) → ℕ} (D : Cut q b a o v)
  (B : I → Coord n J → K)
variable [NumberField K] {x y c d : K} {g : Aut K} {r : Option J → ℕ}
  (ρ : Option (Lowering I J) → ℕ)
  (hρ : Function.Injective ρ)
  (hc : ∀ i j : Option J, ρ (i.map Sum.inr) < ρ (j.map Sum.inr) → r i < r j)

variable (hv : 0 < v)
  (h : Adapted (priorities n r) B b (monomials J n x y c d g).row a)

include hv D h hc in
omit [Fintype I] [Fintype J] in
theorem moved372 (j : J) (hj : v ≤ a (.inr j)) :
    peak371 ρ (level K (LiftChain.expand k B) q v) (.inr j) := by
  obtain ⟨w,hw,hp,he⟩ := compact_row B hv h _ hj
  have hj' : w (.inr j) = 1 := by
    simpa [piece_apply,Matrix.row,monomials] using congrFun he (.inr j)
  refine ⟨_,widen_mem D B w hw,?_,?_⟩
  · intro l
    exact congrArg (fun x => LiftChain.chain x l) hj'
  · rintro (i|⟨z|a,l⟩) ht
    · exact hp (.inl i) (hc (some j) none ht)
    · rfl
    · have hl := hp (.inr a) (hc (some j) (some a) ht)
      cases l <;> simp [widen,LiftChain.chain,hl]

include hv D h hc hρ in
theorem sym372 (i : Fin (n+1)) (hi : v ≤ a (.inl i)) :
    Head (priorities n (flex371 k ρ)) (level K (LiftChain.expand k B) q v) (.inl i)
      ((monomials (Remaining I J k) n x y c d g).row (.inl i)) := by
  obtain ⟨w,hw,hp,he⟩ := compact_row B hv h _ hi
  refine ⟨_,widen_mem D B w hw,?_,?_⟩
  · rintro (j|⟨z|a,l⟩) ht
    · exact False.elim (Nat.not_succ_le_self _ ht)
    · rfl
    · have hl : flex371 k ρ none < flex371 k ρ (some (.inr a,l)) := ht
      have hn : ρ none ≠ ρ (some (.inr a)) := by
        intro ha
        have hi' := hρ ha
        cases hi'
      have hb := (root371 ρ _ _ hl.le).lt_of_ne hn
      have hu := hp (.inr a) (hc none (some a) hb)
      cases l <;> simp [widen,LiftChain.chain,hu]
  · funext j
    rcases j with j|s
    · have hj : w (.inl j) = (monomials J n x y c d g).row (.inl i) (.inl j) := by
        simpa [piece_apply,priorities,block] using congrFun he (.inl j)
      rw [piece_apply,ite_eq_left (by rfl)]
      exact hj
    · have hj : flex371 k ρ (some s) ≠ flex371 k ρ none :=
        fun h' => by cases injective371 ρ k h'
      rw [piece_apply]
      split
      · next hEq => exact False.elim (hj hEq)
      · rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.moved372
#print axioms Erdos366.Skeleton.Neutral.sym372
