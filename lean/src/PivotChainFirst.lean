import PivotChainBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

def prior (L : Fin (2*k) → Prop) (m : ℕ) := ∀ t : Fin (2*k), t.val < m → L t

theorem first (L : Fin (2*k) → Prop) :
    ∃ p : Line k, (∀ t, L t → p ≠ some t) ∧
      (∀ t, (∀ s, p = some s → t < s) → L t) ∧
      (prior L (2*k) ↔ p = none) ∧
      ∀ t : Fin (2*k), (prior L t.val ∧ ¬ L t) ↔ some t = p := by
  let S := univ.filter fun t => ¬ L t
  by_cases he : S.Nonempty
  · let m := S.min' he
    have hn : ¬ L m := (mem_filter.mp (min'_mem S he)).2
    have hl (i : Fin (2*k)) (hi : i < m) : L i := by
      by_contra h
      exact hi.not_ge (min'_le S i (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine ⟨some m,fun t ht h => hn ((Option.some.inj h).symm ▸ ht),
      fun t ht => hl t (ht m rfl),⟨fun h => False.elim (hn (h m m.isLt)),by simp⟩,?_⟩
    intro t
    constructor
    · rintro ⟨h,h'⟩
      exact congrArg some (le_antisymm (le_of_not_gt (fun a => hn (h m a)))
        (le_of_not_gt (fun a => h' (hl t a))))
    · intro h
      exact (Option.some.inj h).symm ▸ (show prior L m.val ∧ ¬ L m from ⟨hl,hn⟩)
  · have hl (i : Fin (2*k)) : L i := by
      by_contra hh
      exact he ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
    exact ⟨none,by simp,fun t _ => hl t,⟨fun _ => rfl,fun _ i _ => hl i⟩,by simp [hl]⟩

theorem running (s z : ℕ → ℕ) (v : ℕ)
    (h : ∀ m < 2*k, min (s m) (z m) = s (m+1))
    (m : ℕ) (hm : m ≤ 2*k) :
    v ≤ s m ↔ v ≤ s 0 ∧ prior (k:=k) (fun i => v ≤ z i.val) m := by
  induction m with
  | zero => simp [prior]
  | succ m ih =>
    rw [← h m hm,le_min_iff,ih (by omega)]
    constructor
    · rintro ⟨⟨ha,hb⟩,hz⟩
      refine ⟨ha,fun i hi => ?_⟩
      by_cases he : i.val = m
      · change v ≤ z i.val; rw [he]; exact hz
      · exact hb i (by omega)
    · rintro ⟨ha,hb⟩
      exact ⟨⟨ha,fun i hi => hb i (by omega)⟩,hb ⟨m,hm⟩ (Nat.lt_succ_self _)⟩

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.first
#print axioms Census.Pivot.running
