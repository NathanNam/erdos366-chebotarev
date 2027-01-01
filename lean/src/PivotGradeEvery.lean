import PivotGradeLift
import PivotGradeScalar

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open GainLink.Packet GainLink NumberField Finset Interlace Station Submodule Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {K I J : Type} [Field K] {k n v : ℕ}

open Census.Pivot
variable {q : Incoming I J k → ℕ} {b : I → ℕ} {a : Coord n J → ℕ}
  {o : Coord n (Remaining I J k) → ℕ} {B : I → Coord n J → K}

variable [Fintype I] [Fintype J] [NumberField K] {x y c d : K} {g : Aut K} {r : Option J → ℕ}

theorem every (hd : x*d-y*c=1) (hr : Function.Injective r)
    (h : Adapted (priorities n r) B b (monomials J n x y c d g).row a)
    (hc : ∀ v, 0 < v → Fintype.card (Active q v) = Fintype.card (Active o v))
    (hcut : ∀ v, 0 < v → Nonempty (Cut q b a o v)) :
    (∀ v, 0 < v → LinearIndependent K (atLevel q (LiftChain.expand k B) v)) ∧
      Adapted (priorities n (order I r k)) (LiftChain.expand k B) q
        (monomials (Remaining I J k) n x y c d g).row o := by
  have rows (v : ℕ) (hv : 0 < v) :
      ∀ i, v ≤ o i → Head (priorities n (order I r k)) (level K (LiftChain.expand k B) q v) i
        ((monomials (Remaining I J k) n x y c d g).row i) := by
    obtain ⟨D⟩ := hcut v hv
    rintro (i|⟨m,l⟩) hi
    · exact symmetric D B hv hr h i ((D.symm i).mp hi)
    rcases (D.outputs m l).mp hi with ⟨t,ht,rfl⟩ | ⟨hs,rfl⟩
    · exact lift_fresh B m t ht
    apply lift_extra D B m
    rcases m with ⟨i,y⟩|j
    · rcases hs with hy | ⟨hz,rfl⟩
      · exact peak_feed B r i y hy
      · exact peak_missing B r i hz
    · exact peak_displaced D B hv hr h j hs
  have all (v : ℕ) (hv : 0 < v) :=
    complete (mono_independent _ n hd g) (hc v hv) (rows v hv)
  exact ⟨fun v hv => (all v hv).1,fun v hv => (all v hv).2⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.every
