import SpliceMetric

/-! Each new scalar receives the price of its selected index in the
acting class. It keeps that same price at every observing piece. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}

open Finset

def subtotal {I : Type} [Fintype I] (q : I → ℕ) (r : I → ℝ) (k : ℕ) :=
  ∑ i, if k ≤ q i then r i else 0

theorem fullSubtotal {I S : Type} [Fintype I] [Fintype S] (a : I → ℕ) (b : S → ℕ)
    (r : I → ℝ) (s : S → ℝ) (k : ℕ) :
    subtotal (Sum.elim a b) (Sum.elim r s) k = subtotal a r k + subtotal b s k := by
  unfold subtotal
  rw [Fintype.sum_sum_type]
  rfl

def lineCost (P : Aut K → Fin (n+1) → ℝ) (e : Event (Aut K))
    (p : Z → Spec) (cl : Z → Aut K) (i : e.Aux p cl n) := P e.who i.val

private theorem masked {I : Type} [Fintype I] (s : I → Prop) (f : I → ℝ)
    (hf : ∀ i, ¬ s i → f i = 0) : (∑ i, f i) = ∑ j : {i // s i}, f j.val := by
  rw [← Finset.sum_subtype (univ.filter s) (by simp) f]
  exact (sum_subset (filter_subset s univ) (by simpa using hf)).symm

theorem local_balance {e : Event (Aut K)} (P : Aut K → Fin (n+1) → ℝ)
    (hr : e.Ready p cl v) (z : Z) (k : ℕ) :
    subtotal (v z) (P (cl z)) k +
        subtotal (e.auxIn p cl n z) (lineCost P e p cl) k =
      subtotal (e.advance p cl v z) (P (cl z)) k +
        subtotal (e.auxOut p cl v z) (lineCost P e p cl) k := by
  by_cases hz : cl z = e.who
  · rw [Event.advance_own hr hz,hz,add_comm (subtotal (e.output p n z) _ _),← sub_eq_sub_iff_add_eq_add]
    unfold subtotal
    rw [← sum_sub_distrib,← sum_sub_distrib]
    rw [masked (e.Selected p cl n) _ (by
      intro i hi
      have he : e.input p n z i = e.output p n z i :=
        Classical.byContradiction fun hh => hi ⟨z,hz,hh⟩
      rw [hr.own z hz,he,sub_self])]
    apply sum_congr rfl
    intro i _
    simp only [Event.residual hr,Event.auxIn,Event.offer,hz,ite_true,lineCost]
  · have h : e.auxOut p cl v z = e.auxIn p cl n z := by
      funext i
      simp only [Event.residual hr,Event.auxIn,Event.offer,hz,ite_false]
    rw [Event.advance_away hr hz,h]

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms local_balance
