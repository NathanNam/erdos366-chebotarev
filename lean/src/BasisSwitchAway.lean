import BasisSwitch
import SpliceGuide

/-! A certificate in an arbitrary other basis. The maps may be dense.
Only the order comparisons and the block priorities enter support
and triangularity. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

section
variable {I K : Type} [Field K] [Fintype I] (σ : K →+* ℂ) (p q : I → ℕ)

theorem priority_volume (M : Matrix I I K) (hd : ∀ i, M i i = 1)
    (hl : ∀ i j, i ≠ j → M i j ≠ 0 → p i < p j) (k : ℕ) :
    Built ((Chain.cut M q k (Equiv.refl _)).map σ) := by
  let _ : LinearOrder I := Guide.rankOrder p
  apply Built.upper
  · intro i j hj
    have hj' : j.val < i.val := hj
    have hp : p j.val ≤ p i.val := Guide.code_le hj'.le
    have hz : M i.val j.val = 0 := Classical.byContradiction fun h =>
      (not_lt.mpr hp) (hl _ _ hj'.ne' h)
    change σ (M i.val j.val) = 0
    rw [hz,map_zero]
  · intro i
    change ‖σ (M i.val i.val)‖ = 1
    rw [hd,map_one,norm_one]

def inverseGuide [DecidableEq I] (M N : Matrix I I K) (hm : N * M = 1)
    (hd : ∀ i, N i i = 1)
    (hl : ∀ i j, i ≠ j → N i j ≠ 0 → q i ≤ q j ∧ p i < p j) :
    Guide M q q p σ where
  e := Equiv.refl _
  C := N
  orders _ := rfl
  support i j h := Classical.byContradiction fun hne =>
    (not_le.mpr h) (hl i j (ne_of_apply_ne q h.ne.symm) hne).1
  built := priority_volume σ p q N hd (fun i j hij hne => (hl i j hij hne).2)
  lead i j _ := by
    rw [hm,Matrix.one_apply]
    by_cases h : i=j <;> simp [h]
end

section
variable {I J K : Type} [Field K] [DecidableEq I] [DecidableEq J]
  (up : Bool) (A : Matrix J I K) (B : Matrix I J K)

theorem exchange_diag (i : I ⊕ J) : exchange up A B i i = 1 := by
  cases up <;> cases i <;> simp [exchange]

theorem exchange_support (a : I → ℕ) (b : J → ℕ) (p : I ⊕ J → ℕ)
    (hq : ∀ i j, if up then b j ≤ a i else a i ≤ b j)
    (hp : ∀ i j, if up then p (.inr j) < p (.inl i) else p (.inl i) < p (.inr j))
    (i j : I ⊕ J) (hij : i ≠ j) (hne : exchange up A B i j ≠ 0) :
    Sum.elim a b i ≤ Sum.elim a b j ∧ p i < p j := by
  cases up <;> cases i <;> cases j <;>
    simp [exchange,Matrix.one_apply] at hij hne hp hq ⊢
  all_goals first | exact ⟨hq _ _,hp _ _⟩ | contradiction

variable [Fintype I] [Fintype J]

theorem exchange_inv : exchange up (-A) (-B) * exchange up A B = 1 := by
  cases up <;> simp [exchange,Matrix.fromBlocks_multiply]

def awayGuide (a : I → ℕ) (b : J → ℕ) (p : I ⊕ J → ℕ) (σ : K →+* ℂ)
    (hq : ∀ i j, if up then b j ≤ a i else a i ≤ b j)
    (hp : ∀ i j, if up then p (.inr j) < p (.inl i) else p (.inl i) < p (.inr j)) :
    Guide (exchange up A B) (Sum.elim a b) (Sum.elim a b) p σ :=
  inverseGuide σ p _ _ _ (exchange_inv up A B) (exchange_diag up (-A) (-B))
    (exchange_support up (-A) (-B) a b p hq hp)
end
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms priority_volume
#print axioms inverseGuide
#print axioms exchange_support
#print axioms exchange_inv
#print axioms awayGuide
