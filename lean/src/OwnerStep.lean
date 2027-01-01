import OwnerBase

/-! The same extension of the price vector preserves both the exact
active totals and the provenance of every auxiliary coordinate. -/

namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Net
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
variable {A : Net K Z n} {e : Event (Aut K)} {r : InfinitePlace K → A.S → ℝ}

def updated (x y c d : K) (A : Net K Z n) (p : Z → Spec) (cl : Z → Aut K)
    (v : State Z n) (e : Event (Aut K)) (r : InfinitePlace K → A.S → ℝ) :
    InfinitePlace K → (A.add p cl x y c d v e).S → ℝ :=
  fun u => Sum.elim (r u)
    (lineCost (fun g i => gs n (costAt x y u g) i.val) e p cl)

theorem Balances.append (c d : K) (h : Balances A x y p cl v r)
    (hr : e.Ready p cl v) :
    Balances (A.add p cl x y c d v e) x y p cl (e.advance p cl v)
      (updated x y c d A p cl v e r) := by
  intro u z k
  have hh := h u z k
  unfold incoming outgoing coordsPrice at hh ⊢
  dsimp only [updated,Net.add]
  simp only [fullSubtotal] at hh
  erw [fullSubtotal,fullSubtotal,fullSubtotal,fullSubtotal]
  have ht := local_balance (fun g i => gs n (costAt x y u g) i.val) hr z k
  linarith only [hh,ht]

theorem Owned.append (p : Z → Spec) (cl : Z → Aut K)
    (v : State Z n) (e : Event (Aut K)) (h : Owned A x y c d r) (hc : A.Corner) :
    Owned (A.add p cl x y c d v e) x y c d (updated x y c d A p cl v e r) := by
  let B := pick (e.Selected p cl n) (mono n x y c d e.who)
  let C := place (e.Selected p cl n) (mono n d (-y) (-c) x e.who)
  rintro (s|s)
  · obtain ⟨g,i,hp,hs⟩ := h s
    refine ⟨g,i,hp,?_⟩
    rcases hs with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact Or.inl ⟨fun j => (old_left A.X B C e.up s j).trans (hl j),
        fun j => (old_right A.X B C e.up s j).trans (hr j)⟩
    · exact Or.inr ⟨fun j => (old_left A.X B C e.up s j).trans (hl j),
        fun j => (old_right A.X B C e.up s j).trans (hr j)⟩
  · refine ⟨e.who,s.val,fun _ => rfl,?_⟩
    cases hu : e.up
    · exact Or.inr ⟨new_left_zero A.X B C e.up hu s,new_right A.X B C e.up hu hc s⟩
    · exact Or.inl ⟨new_left A.X B C e.up hu s,new_right_zero A.X B C e.up hu s⟩

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms Balances.append
#print axioms Owned.append
