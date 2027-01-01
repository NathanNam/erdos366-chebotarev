import SpliceRank

/-! All products are taken on I ⊕ (S ⊕ J), the continuing coordinates,
previous emissions and fresh coordinates respectively. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

variable {I S J K : Type} [Field K]
abbrev Space (I S J : Type) := I ⊕ (S ⊕ J)

def prior (I S J : Type) : Space I S J ≃ ((I ⊕ S) ⊕ J) := (Equiv.sumAssoc I S J).symm

def fresh (I S J : Type) : Space I S J ≃ ((I ⊕ J) ⊕ S) :=
  (Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm S J)).trans (prior I J S)

def older (J : Type) [DecidableEq J] (M : Matrix (I ⊕ S) (I ⊕ S) K) :=
  (liftBasis J M).submatrix (prior I S J) (prior I S J)

def recent (S : Type) [DecidableEq S] (N : Matrix (I ⊕ J) (I ⊕ J) K) :=
  (liftBasis S N).submatrix (fresh I S J) (fresh I S J)

def joint (a : I → ℕ) (b : S → ℕ) (c : J → ℕ) := Sum.elim a (Sum.elim b c)

variable [Fintype J]
omit [Fintype J] in
theorem internal_recent [DecidableEq S] (r : Option S → ℕ)
    (N : Matrix (I ⊕ J) (I ⊕ J) K) :
    Internal (blockRank I (r ∘ parent)) (recent S N) := by
  rintro (i|i|i) (j|j|j) h <;>
    simp [recent,fresh,prior,liftBasis,blockRank,parent,Matrix.one_apply] at h ⊢
  exact ne_of_apply_ne (fun t => r (some t)) h

theorem stable_blocks (r : Option S → ℕ) (up : Bool) (i j : Space I S J) :
    blockRank I (nextRank r up) i ≤ blockRank I (nextRank r up) j →
    blockRank I (r ∘ parent) i ≤ blockRank I (r ∘ parent) j := by
  cases i <;> cases j <;> exact stable r up

theorem fine (r : Option S → ℕ) (up : Bool) (i j : I ⊕ J) :
    blockRank I (nextRank r up) ((fresh I S J).symm (.inl i)) ≤
      blockRank I (nextRank r up) ((fresh I S J).symm (.inl j)) →
      localRank I J up i ≤ localRank I J up j := by
  cases i <;> cases j <;> exact Nat.le_of_add_le_add_left

variable [Fintype I] [Fintype S] [DecidableEq S] [DecidableEq J]
  {σ : K →+* ℂ} {r : Option S → ℕ} {up : Bool} {a b c : I → ℕ}
  {q o : S → ℕ} {m l : J → ℕ} {M : Matrix (I ⊕ S) (I ⊕ S) K}
  {N : Matrix (I ⊕ J) (I ⊕ J) K}

namespace Guide
def reshape {T : Type} [Fintype T] {U : Matrix T T K}
    {x y p x' y' p' : T → ℕ} (D : Guide U x y p σ)
    (hx : x = x') (hy : y = y') (hp : p = p') : Guide U x' y' p' σ where
  e := D.e
  C := D.C
  orders := by subst x' y'; exact D.orders
  support := by subst x' y'; exact D.support
  built := by subst y'; exact D.built
  lead := by subst p'; exact D.lead

def early (D : Guide M (Sum.elim a q) (Sum.elim b o) (blockRank I r) σ) (m : J → ℕ) :
    Guide (older J M) (joint a q m) (joint b o m) (blockRank I (r ∘ parent)) σ := by
  let d := blockRank I (r ∘ parent) ∘ (prior I S J).symm
  have hr : ∀ i j, d (.inl i) ≤ d (.inl j) → blockRank I r i ≤ blockRank I r j := by
    rintro (i|i) (j|j) h <;> exact h
  refine ((D.pad m d hr).pull (prior I S J)).reshape ?_ ?_ ?_
  · funext i; rcases i with (i|i|i) <;> rfl
  · funext i; rcases i with (i|i|i) <;> rfl
  · funext i; exact congrArg (blockRank I (r ∘ parent)) ((prior I S J).symm_apply_apply i)

def late (E : Guide N (Sum.elim b m) (Sum.elim c l) (localRank I J up) σ)
    (r : Option S → ℕ) (o : S → ℕ) :
    Guide (recent S N) (joint b o m) (joint c o l) (blockRank I (nextRank r up)) σ := by
  let d := blockRank I (nextRank r up) ∘ (fresh I S J).symm
  refine ((E.pad o d (fine r up)).pull (fresh I S J)).reshape ?_ ?_ ?_
  · funext i; rcases i with (i|i|i) <;> rfl
  · funext i; rcases i with (i|i|i) <;> rfl
  · funext i; exact congrArg (blockRank I (nextRank r up)) ((fresh I S J).symm_apply_apply i)

def splice (D : Guide M (Sum.elim a q) (Sum.elim b o) (blockRank I r) σ)
    (E : Guide N (Sum.elim b m) (Sum.elim c l) (localRank I J up) σ) :
    Guide (older J M * recent S N) (joint a q m) (joint c o l)
      (blockRank I (nextRank r up)) σ :=
  (D.early m).act (E.late r o) (stable_blocks r up)
    (internal_recent r E.C) (internal_recent r N)
end Guide

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms internal_recent
#print axioms Guide.splice
