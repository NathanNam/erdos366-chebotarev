import PivotGradePeaks

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open GainLink.Packet GainLink NumberField Finset Interlace Station Submodule Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {K I J : Type} [Field K] {k n v : ℕ}

open Census.Pivot
variable {q : Incoming I J k → ℕ} {b : I → ℕ} {a : Coord n J → ℕ}
  {o : Coord n (Remaining I J k) → ℕ} (D : Cut q b a o v)
  (B : I → Coord n J → K)

def sweep (q : Incoming I J k → ℕ) (v : ℕ) (d : Lowering I J) :
    Coord n (Remaining I J k) → K :=
  ∑ t : Fin (2*k), if live q v d t then LiftChain.fresh d t else 0

theorem sweep_mem (q : Incoming I J k → ℕ) (v : ℕ) (d : Lowering I J) :
    sweep q v d ∈ level K (LiftChain.expand k B) q v := by
  refine Submodule.sum_mem _ fun t _ => ?_
  split
  · next ht => exact fresh_mem B d t ht
  · exact zero_mem _

theorem sweep_on (d : Lowering I J) (t : Fin (2*k)) :
    sweep (n:=n) (K:=K) q v d (.inr (d,some t)) = if live q v d t then 1 else 0 := by
  rw [sweep,Finset.sum_apply,sum_eq_single t]
  · split <;> simp [LiftChain.fresh]
  · intro a _ ha
    split <;> simp [LiftChain.fresh,Ne.symm ha]
  · simp

theorem sweep_off (d : Lowering I J) (a : Coord n (Remaining I J k))
    (ha : ∀ t, a ≠ .inr (d,some t)) : sweep (K:=K) q v d a = 0 := by
  rw [sweep,Finset.sum_apply]
  apply sum_eq_zero
  intro t _
  split <;> simp [LiftChain.fresh,ha]

theorem sweep_peak (d : Lowering I J) :
    sweep (n:=n) (K:=K) q v d (.inr (d,D.p d)) = 0 := by
  cases h : D.p d with
  | none => exact sweep_off _ _ (by simp)
  | some t => rw [sweep_on,ite_eq_right (fun ht => D.inactive d t ht h)]

theorem first_live (d : Lowering I J) (l : Line k) (h : pos (D.p d) < pos l) :
    ∃ t, l = some t ∧ live q v d t := by
  cases l with
  | none => exact False.elim (Nat.not_lt_zero _ h)
  | some t =>
    refine ⟨t,rfl,D.earlier d t ?_⟩
    intro s hs
    rw [hs] at h
    simp only [pos] at h
    omega

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.sweep_mem
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.sweep_on
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.sweep_off
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.sweep_peak
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.first_live
