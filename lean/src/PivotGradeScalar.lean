import PivotGradeClear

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

variable [Fintype I] [Fintype J] [NumberField K] {x y c d : K} {g : Aut K} {r : Option J → ℕ}

theorem scalar {U : Submodule K (Coord n (Remaining I J k) → K)} (z : Coord n (Remaining I J k) → K)
    (s : Remaining I J k) (hz : z ∈ U) (hs : z (.inr s) = 1)
    (hl : ∀ a, order I r k (some s) < order I r k (block a) → z a = 0) :
    Head (priorities n (order I r k)) U (.inr s)
      ((monomials (Remaining I J k) n x y c d g).row (.inr s)) := by
  refine ⟨z,hz,hl,?_⟩
  funext i
  rw [piece_apply]
  rcases i with j|a
  · have hh : order I r k none ≠ order I r k (some s) :=
      fun e => by cases order_inj r k e
    split
    · next he => exact False.elim (hh he)
    · rfl
  · by_cases h : a = s
    · subst a
      simp [hs,Matrix.row,monomials]
    · have hh : order I r k (some a) ≠ order I r k (some s) :=
        fun e => h (Option.some.inj (order_inj r k e))
      split
      · next he => exact False.elim (hh he)
      · simp [Matrix.row,monomials,Ne.symm h]

theorem lift_fresh (m : Lowering I J) (t : Fin (2*k)) (ht : live q v m t) :
    Head (priorities n (order I r k)) (level K (LiftChain.expand k B) q v) (.inr (m,some t))
      ((monomials (Remaining I J k) n x y c d g).row (.inr (m,some t))) := by
  refine scalar _ _ (fresh_mem B m t ht) (by simp [LiftChain.fresh]) ?_
  intro a ha
  have hn : a ≠ .inr (m,some t) := by rintro rfl; exact lt_irrefl _ ha
  simp [LiftChain.fresh,hn]

theorem pos_inj {a b : Line k} (he : pos a = pos b) : a = b := by
  cases a <;> cases b <;> simp only [pos] at he
  · rfl
  · omega
  · omega
  · exact congrArg some (Fin.ext (by omega))

theorem lift_extra (m : Lowering I J) (hm : Peak r (level K (LiftChain.expand k B) q v) m) :
    Head (priorities n (order I r k)) (level K (LiftChain.expand k B) q v) (.inr (m,D.p m))
      ((monomials (Remaining I J k) n x y c d g).row (.inr (m,D.p m))) := by
  obtain ⟨z,hz,hi,hg⟩ := hm
  refine scalar _ _ (Submodule.smul_mem _ (LiftChain.chain (1:K) (D.p m))
    (add_mem hz (sweep_mem B q v m))) ?_ ?_
  · rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,hi,sweep_peak D,add_zero]
    cases D.p m <;> simp [LiftChain.chain]
  intro a ha
  rw [Pi.smul_apply,Pi.add_apply]
  suffices z a + sweep q v m a = 0 by rw [this,smul_zero]
  have he := root_le r _ _ ha.le
  rcases (le_iff_lt_or_eq.mp he) with hl|hl
  · rw [hg a hl,sweep_off,zero_add]
    rintro t rfl
    exact lt_irrefl _ hl
  have hu := Guide.code_inj (tier (I:=I) r) hl
  rcases a with j|⟨m',l⟩
  · change some m = none at hu
    cases hu
  change some m = some m' at hu
  have hj := Option.some.inj hu
  subst m'
  have hp := position_le r m (D.p m) l ha.le
  have hn : D.p m ≠ l := by intro e; subst l; exact lt_irrefl _ ha
  have ht : pos (D.p m) < pos l := hp.lt_of_ne (fun h => hn (pos_inj h))
  obtain ⟨t,rfl,hLive⟩ := first_live D m l ht
  rw [hi,sweep_on,ite_eq_left hLive]
  simp [LiftChain.chain]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.scalar
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.lift_fresh
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.lift_extra

#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.pos_inj
