import BK78Fork

namespace Erdos366.RecursiveGate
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate
open Erdos366.RawPacket Erdos366.DigitMotion

variable {F : Type} [Field F] [Fintype F] {n N : ℕ} {I J B C : Sector}
    {β : Type} [inst : Fintype β]

/-- Inversion of a realized gate, retaining the two realized sublayouts. -/
def Parts {J : Sector} {n : ℕ} (l : Layout I J n) (z : Input T F J n) : Prop :=
  match l with
  | .leaf B n _ => z = atom T F B n
  | @Layout.fork _ B C k J _ _ l r =>
    ∃ (x : Input T F B k) (y : Input T F C k), Built T F l x ∧ Built T F r y ∧ Joined I x y z

theorem unpack_built {l : Layout I J n} {z : Input T F J n} (a : Built T F l z) :
    Parts l z := by
  cases a with
  | leaf => exact rfl
  | fork p q e => exact ⟨_,_,p,q,e⟩

/-- Evaluate every realized layout in a single ambient block. This is
uniform over the supplied attachments of the original realization. -/
theorem track_tree {l : Layout I J n} {tag : β → Sector} {m : β → ℕ} {s : Tree β Unit}
    {a : Table α F m N} {z : Input T F J n}
    (idx : Indexed l tag m s) (made : Built T F l z) (hn : n ≤ N) (ok : Matches u a) :
    Tracks tag a I s z := by
  revert inst
  induction idx with
  | tip B n h =>
    intro inst
    have eq := unpack_built made
    change z = atom T F B n at eq
    subst z
    have he : inst = PUnit.fintype := Subsingleton.elim _ _
    subst inst
    exact tip_tracks ok
  | @fork B C J n j g l r β γ ρ _ _ tag m s t e p q x y =>
    intro inst
    obtain ⟨z₁,z₂,b,c,d⟩ := unpack_built made
    have h : n ≤ N := by omega
    exact fork_tracks e j hn
      (x b h (ok.mono fun _ hi k => hi (left e k)))
      (y c h (ok.mono fun _ hi k => hi (right e k))) d

end
end Erdos366.RecursiveGate
