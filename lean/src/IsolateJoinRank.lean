import IsolateJoinCoord

namespace Global366.SlotEnergy.Component.Join
open Submodule GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K I J P Q : Type} [Field K]

open Splice Finset

/-- Finite tie-breaking, preserving strict comparisons of signed offsets. -/
theorem orderRanks [Fintype J] (w : J → ℤ) :
    ∃ r : J → ℕ, Function.Injective r ∧ ∀ i j, r i ≤ r j → w i ≤ w j := by
  let s (i : J) := univ.filter (fun k => w k ≤ w i)
  let p (i : J) := (s i).card
  refine ⟨Guide.code p,Guide.code_inj p,?_⟩
  intro i j h
  by_contra! he
  have hs : s j ⊂ s i := by
    constructor
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ k,(mem_filter.mp hk).2.trans he.le⟩
    · intro hji
      exact he.not_ge (mem_filter.mp (hji (mem_filter.mpr ⟨mem_univ i,le_rfl⟩))).2
  exact (card_lt_card hs).not_ge (Guide.code_le (p:=p) h)

variable {S : I → Type} (E : ∀ c, S c ↪ J) (p : ∀ c, Option (S c) → ℕ)
  (hd : ∀ c d, c ≠ d → ∀ i j, E c i ≠ E d j)

include hd in
theorem commonOffsets :
    ∃ w : Option J → ℤ, ∀ c i, w (i.map (E c)) = (p c i : ℤ) - p c none := by
  let a : (Σ c, S c) → J := fun x => E x.1 x.2
  let b : (Σ c, S c) → ℤ := fun x => (p x.1 (some x.2) : ℤ) - p x.1 none
  have ha : Function.Injective a := by
    rintro ⟨c,i⟩ ⟨d,j⟩ h
    by_cases hc : c = d
    · subst d
      exact congrArg (Sigma.mk c) ((E c).injective h)
    · exact False.elim (hd c d hc i j h)
  refine ⟨fun j => j.elim 0 (Function.extend a b (fun _ => 0)),?_⟩
  rintro c (_|i)
  · exact (sub_self _).symm
  · exact ha.extend_apply b (fun _ => 0) ⟨c,i⟩

/-- All clusters share just the symmetric block. Only relative comparisons matter. -/
theorem glueRanks [Fintype J] (hp : ∀ c, Function.Injective (p c))
    (h : ∀ c d, c ≠ d → ∀ i j, E c i ≠ E d j) :
    ∃ r : Option J → ℕ, Function.Injective r ∧
      ∀ c i j, p c i ≤ p c j ↔ r (i.map (E c)) ≤ r (j.map (E c)) := by
  obtain ⟨w,hw⟩ := commonOffsets E p h
  obtain ⟨r,hr,hwr⟩ := orderRanks w
  refine ⟨r,hr,?_⟩
  have he (c : I) (i j : Option (S c)) (hij : r (i.map (E c)) ≤ r (j.map (E c))) : p c i ≤ p c j := by
    have hh := hwr _ _ hij
    rw [hw c i,hw c j] at hh
    omega
  intro c i j
  refine ⟨fun hij => ?_,he c i j⟩
  by_contra! ht
  exact ht.ne (congrArg (fun k => r (k.map (E c))) (hp c (le_antisymm (he c j i ht.le) hij)))

end
end Global366.SlotEnergy.Component.Join
open Global366.SlotEnergy.Component.Join
#print axioms orderRanks
#print axioms commonOffsets
#print axioms glueRanks
