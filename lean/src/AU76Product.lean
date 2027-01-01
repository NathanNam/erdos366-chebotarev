import AU76Probe

namespace Erdos366.Projection
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {κ β : Type} [Finite κ] {F : κ → α → Type} [∀ l i, Finite (F l i)]
    [∀ l i, Ring (F l i)] {t : Tree β Unit}

abbrev Fibre (F : κ → α → Type) (i : α) := ∀ l, F l i

def times (F : α → Type) [∀ i, Ring (F i)] : Unit → ∀ i, F i →+ F i →+ F i :=
  fun _ _ => AddMonoidHom.mul

def readAt (F : κ → α → Type) [∀ l i, Ring (F l i)] (l : κ) :
    ∀ i, Fibre F i →+ F l i :=
  fun _ => Pi.evalAddMonoidHom _ l

variable {w : ∀ i, P i → Fibre F i} {z : β → ∀ i, P i → Fibre F i}

def coord (l : κ) (w : ∀ i, P i → Fibre F i) := fun i a => w i a l

def leavesAt (l : κ) (z : β → ∀ i, P i → Fibre F i) := fun n => coord l (z n)

omit [Finite κ] [∀ l i, Finite (F l i)] [∀ l i, Ring (F l i)] in
theorem coordinate_floor (hw : Floor Γ J w) (l : κ) :
    Floor Γ J (coord l w) :=
  ⟨hw.1.mono fun _ hi _ _ e => congrFun (hi e) l,hw.2.map fun _ v => v l⟩

omit [Finite κ] [∀ l i, Finite (F l i)] [∀ l i, Ring (F l i)] in
theorem coordinate_stocks (hz : Stocks Γ z t) (l : κ) :
    Stocks Γ (leavesAt l z) t := by
  induction t with
  | leaf J n => exact coordinate_floor (J := J) (w := z n) hz l
  | node _ _ _ _ ih ik => exact ⟨ih hz.1,ik hz.2⟩

/-- Projecting a single ring evaluation gives stable realizations
of every coordinate term, including after further extensions. -/
theorem coordinates (ht : Ordered I t) (hw : Stable Γ I (times (Fibre F)) z t w) (l : κ) :
    Stable Γ I (times (F l)) (leavesAt l z) t (coord l w) := by
  refine ⟨coordinate_floor hw.1 l,?_⟩
  intro Q _ _ Δ j e
  exact map_run (g := times (F l)) ht (readAt F l) (fun _ _ _ _ => rfl) (hw.2 e)

def productHom {R : Type} [Ring R] (π : ∀ l i, R →+* F l i) :
    ∀ i, R →+* Fibre F i := fun i => RingHom.pi (fun l => π l i)

def readTap (T : Series u) (J : Sector) (F : κ → α → Type)
    [∀ l i, Finite (F l i)] [∀ l i, Ring (F l i)] (l : κ) (ha : a ≤ h) :
    Test T (Fibre F) J h :=
  tapTest T J (readAt F l) ha

end
end Erdos366.Projection
