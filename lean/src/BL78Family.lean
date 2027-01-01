import BL78Ports

namespace Erdos366.JointGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate

variable {V β : Type} [Fintype V] [Fintype β] {F : V → Type}
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] {I J : Sector}
    {tag : β → Sector} {d : β → V → ℕ} {s : Tree β Unit} {n N : V → ℕ}

abbrev Rows (F : V → Type) (N : V → ℕ) := ∀ v, Letter (F v) (N v)
abbrev RawRows (F : V → Type) (N : V → ℕ) := Words F N

def along (F : V → Type) [∀ v, Field (F v)] (N : V → ℕ) :=
  fun (v : V) (_ : Unit) (_ : α) => op (F v) (N v)

def wire (F : V → Type) [∀ v, Field (F v)] (d : β → V → ℕ) (N : V → ℕ)
    (v : V) : Table α (F v) (fun b => d b v) (N v) :=
  fun b _ w => packIn (F v) (d b v) (N v) (w ())

def feed (F : V → Type) [∀ v, Field (F v)] (d : β → V → ℕ) (N : V → ℕ)
    (b : β) (i : α) (w : Boards F d) : Rows F N :=
  fun v => wires (wire F d N v) b i (w v)

def Grouped (tag : β → Sector) (d : β → V → ℕ) (N : V → ℕ)
    (I : Sector) (s : Tree β Unit) (z : ∀ v, Input T (F v) J (n v)) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Λ : Ctx T Q) (j : ∀ i, Q i → Boards F d) (b : Asymptotic u)
    (y : ∀ i, Q i → Rows F N) (e : ∀ i, Q i ≃ Domain z i),
    FreePath (desks T F tag d) Λ j b ∧
    Stable Λ I (multiplyAt (along F N)) (pull (feed F d N) j) s y ∧
    (product z).Iso Λ e ∧ ∀ᶠ i in u, ∀ w v,
      y i w v = packIn (F v) (n v) (N v) ((z v).val i (e i w v))

theorem group_runs {z : ∀ v, Input T (F v) J (n v)}
    (ho : Ordered I s)
    (a : ∀ v, Tracks tag (wire F d N v) I s (z v)) :
    Grouped tag d N I s z := by
  unfold Tracks at a
  choose Q fin ne Λ j b y e p r a₁ a₂ using a
  obtain ⟨A,_,_,Ω,k,g,q,h,_,t⟩ :=
    persistent_product (G := fun v _ => Letter (F v) (N v)) (m := along F N)
      (x := fun v => wires (wire F d N v)) ho p r
  have u₁ := (family_iso a₁).trans h
  refine ⟨_,_,_,_,_,_,_,_,q,t,u₁,?_⟩
  filter_upwards [eventually_all.mpr a₂] with i hi
  exact fun w v => hi v (g i w v)

theorem grouped_tree {l : ∀ v, Layout I J (n v)} {z : ∀ v, Input T (F v) J (n v)}
    (ho : Ordered I s) (idx : ∀ v, Indexed (l v) tag (fun b => d b v) s)
    (made : ∀ v, Built T (F v) (l v) (z v)) (hn : ∀ v, n v ≤ N v) :
    Grouped tag d N I s z := by
  apply group_runs ho
  intro v
  exact track_tree (idx v) (made v) (hn v) (.of_forall fun _ _ _ => rfl)

end
end Erdos366.JointGate
