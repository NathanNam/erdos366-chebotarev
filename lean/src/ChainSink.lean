import ChainRun

/-! Compare a continuing line with fresh lines in descending index order,
retaining the minima. Insert each split immediately before its maximum. -/
namespace Global366.SlotEnergy.Component.Chain
open TwoLines
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {N : ℕ}

def sink (a : Fin N) : (t : ℕ) → a.val + t < N → List (Act (Fin N))
  | 0, _ => []
  | t+1, h => ⟨a,⟨a.val+t+1,by omega⟩,⟨a.val+t,by omega⟩,.scalar⟩ ::
      sink a t (by omega)

theorem sink_valid (a : Fin N) (t : ℕ) (h : a.val + t < N) (l : List (Fin N))
    (zs : List (Act (Fin N)))
    (hb : ∀ d ∈ l, d.val < a.val ∨ a.val + t ≤ d.val)
    (hz : ∀ l', (∀ d ∈ l', d ∈ l ∨ a.val ≤ d.val ∧ d.val < a.val+t) → Valid l' zs) :
    Valid l (sink a t h ++ zs) := by
  induction t generalizing l with
  | zero => exact hz l (fun d hd => Or.inl hd)
  | succ t ih =>
    rw [sink,List.cons_append,Valid]
    refine ⟨?_,?_,?_,?_⟩
    · change a.val ≤ a.val+t
      omega
    · change a.val+t < a.val+t+1
      omega
    · intro d hd hh
      change d.val < a.val+t+1 at hh
      change d.val < a.val
      have := hb d hd
      omega
    · apply ih
      · intro d hd
        rcases List.mem_cons.mp hd with he|hd
        · subst d
          exact Or.inr le_rfl
        · have := hb d hd
          omega
      · intro l' hl'
        apply hz l'
        intro d hd
        rcases hl' d hd with hmem|he
        · rcases List.mem_cons.mp hmem with he|hd'
          · subst d
            right
            change a.val ≤ a.val+t ∧ a.val+t < a.val+(t+1)
            omega
          · exact Or.inl hd'
        · right; omega

theorem sink_outside (a : Fin N) (t : ℕ) (h : a.val+t < N) (o : Fin N → ℕ)
    (r : Fin N) (hr : r.val < a.val ∨ a.val+t < r.val) :
    orders o (sink a t h) r = o r := by
  induction t generalizing o with
  | zero => rfl
  | succ t ih =>
    rw [sink,orders,ih (by omega) _ (by omega)]
    have he : r ≠ a := by intro e; subst r; omega
    simp only [move,ite_eq_right he]
    exact ite_eq_right (by intro e; have := congrArg Fin.val e; dsimp at this; omega)

theorem orders_append {I : Type} [LinearOrder I] (l z : List (Act I)) (o : I → ℕ) :
    orders o (l ++ z) = orders (orders o l) z := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih => exact ih (move o a.i a.j)

end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms sink_valid
#print axioms sink_outside
