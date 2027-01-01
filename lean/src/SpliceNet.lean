import SpliceSeed

/-! One matrix, one injection of block priorities, and the list of
auxiliary inputs and outputs. The matrix is independent of the piece
and embedding. Adding a new event keeps all the earlier scalar rows. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000

structure Net (K Z : Type) (n : ℕ) where
  S : Type
  fin : Fintype S
  dec : DecidableEq S
  X : Matrix (Coord n S) (Coord n S) K
  r : Option S → ℕ
  src : Z → S → ℕ
  dst : Z → S → ℕ

attribute [instance] Net.fin Net.dec

namespace Net
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n : ℕ}

def beginNet (K Z : Type) [Field K] (n : ℕ) : Net K Z n where
  S := Empty
  fin := inferInstance
  dec := inferInstance
  X := 1
  r := emptyRanks
  src _ _ := 0
  dst _ _ := 0

def add (A : Net K Z n) (p : Z → Spec) (cl : Z → Aut K)
    (x y c d : K) (v : State Z n) (e : Event (Aut K)) : Net K Z n where
  S := A.S ⊕ e.Aux p cl n
  fin := inferInstance
  dec := inferInstance
  X := older (e.Aux p cl n) A.X * recent A.S (physical (e.Selected p cl n) e.up x y c d e.who)
  r := nextRank A.r e.up
  src z := Sum.elim (A.src z) (e.auxIn p cl n z)
  dst z := Sum.elim (A.dst z) (e.auxOut p cl v z)

def Valid (A : Net K Z n) (p : Z → Spec) (cl : Z → Aut K)
    (x y c d : K) (v : State Z n) : Prop :=
  Function.Injective A.r ∧
    ∀ (z : Z) (σ : K →+* ℂ), Nonempty (Guide
      (A.X * liftBasis A.S (mono n d (-y) (-c) x (cl z)))
      (Sum.elim (start p n z) (A.src z))
      (Sum.elim (v z) (A.dst z)) (blockRank _ A.r) σ)

theorem init (p : Z → Spec) (cl : Z → Aut K) (n : ℕ) (hd : x*d-y*c=1) :
    (beginNet K Z n).Valid p cl x y c d (start p n) := by
  refine ⟨?_,fun z σ => seed σ n ((p z).base n) hd (cl z)⟩
  change Function.Injective emptyRanks
  exact fun _ _ _ => Subsingleton.elim _ _

variable {A : Net K Z n} {p : Z → Spec} {cl : Z → Aut K}
    {v w : State Z n} {e : Event (Aut K)}

theorem step (hd : x*d-y*c=1) (h : A.Valid p cl x y c d v) (hr : e.Ready p cl v) :
    (A.add p cl x y c d v e).Valid p cl x y c d (e.advance p cl v) := by
  refine ⟨next_inj A.r e.up h.1,?_⟩
  intro z σ
  obtain ⟨D⟩ := h.2 z σ
  obtain ⟨E⟩ := local_guide σ hd hr z
  have G := D.splice E
  unfold read at G
  rw [telescope _ _ (inv_mono n hd (cl z))] at G
  exact ⟨G⟩

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.init
#print axioms Net.step
