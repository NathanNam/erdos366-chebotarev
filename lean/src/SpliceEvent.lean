import SpliceRank
import OwnEnd
import BasisSwitchAway

/-! One exchange read in the basis of the observing piece.
A different observer sees a conjugate of the very same matrix. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

open Interlace GainLink.Packet

def ownGuide {K I : Type} [Field K] [Fintype I] [DecidableEq I] (σ : K →+* ℂ)
    (s : I → Prop) (up : Bool) (a b : I → ℕ) (off : ∀ i, ¬s i → b i = a i)
    (h : ∀ i, if up then a i ≤ b i else b i ≤ a i) :
    Guide (Own.U K s up) (Own.q s a b) (Own.o s a b) (localRank I (Own.J s) up) σ where
  e := Own.swap s
  C := Own.C K s up
  orders := Own.orders s a b off
  support := Own.support K s up a b off h
  built := Own.built σ s up _
  lead := by
    intro i j hij
    rw [Own.product]
    rcases i with (i|i) <;> rcases j with (j|j)
    · cases up <;> simp [Matrix.one_apply]
    · cases hu : up
      · simp
      · have hs := sides true i j
        rw [hu] at hij
        exact False.elim ((not_le.mpr (show localRank _ _ true (.inr j) <
          localRank _ _ true (.inl i) from hs)) hij)
    · cases hu : up
      · have hs := sides false j i
        rw [hu] at hij
        exact False.elim ((not_le.mpr (show localRank _ _ false (.inl j) <
          localRank _ _ false (.inr i) from hs)) hij)
      · simp
    · cases up <;> simp [Matrix.one_apply]

variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
    {n : ℕ} {p : Z → Spec} {cl : Z → Aut K} {v : State Z n} {e : Event (Aut K)}

def read (H R : Matrix (Fin (n+1)) (Fin (n+1)) K) {T : Type}
    [Fintype T] [DecidableEq T]
    (U : Matrix (Fin (n+1) ⊕ T) (Fin (n+1) ⊕ T) K) :=
  liftBasis T H * U * liftBasis T R

theorem local_guide (σ : K →+* ℂ) (hd : x*d-y*c=1) (hr : e.Ready p cl v) (z : Z) :
    Nonempty (Guide
      (read (mono n x y c d (cl z)) (mono n d (-y) (-c) x (cl z))
        (physical (e.Selected p cl n) e.up x y c d e.who))
      (Sum.elim (v z) (e.auxIn p cl n z))
      (Sum.elim (e.advance p cl v z) (e.auxOut p cl v z))
      (localRank _ _ e.up) σ) := by
  unfold read
  by_cases hz : cl z = e.who
  · obtain ⟨hi,ho,hf⟩ := Event.own_lists hr hz
    rw [hz,physical_own _ _ hd,Event.advance_own hr hz,hi,ho]
    exact ⟨ownGuide σ _ _ _ _ hf (Event.inside hr hz)⟩
  · obtain ⟨ha,hb⟩ := Event.no_exchange hr hz
    rw [physical_read _ _ hd,ha,hb]
    refine ⟨awayGuide _ _ _ _ _ _ σ ?_ (sides e.up)⟩
    intro i j
    simpa only [Event.auxIn,Event.offer,hz,ite_false] using hr.guard z hz i

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms ownGuide
#print axioms local_guide
