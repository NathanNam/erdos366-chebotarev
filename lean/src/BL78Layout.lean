import BL78Bundle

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

open Erdos366.FreshGate (ambient)
variable {S : Shape} {δ : ℝ}

omit [Fintype β] in
/-- Multiplying all word lengths preserves the entire labelled layout,
including intermediate sectors, even for unbalanced trees. -/
theorem resize {r : ℕ} {l : Layout ambient J r} {m : β → ℕ}
    (a : Indexed l tag m s) (k : ℕ) :
    ∃ w : Layout ambient J (r*k), Indexed w tag (fun b => m b*k) s ∧
      shape (plan w) = shape (plan l) ∧ (Directed δ l → Directed δ w) := by
  induction a with
  | tip B r h => exact ⟨_,.tip B (r*k) h,rfl,id⟩
  | @fork B C J r j g l u β γ ρ _ _ tag m s t e p q L R =>
    obtain ⟨l',a,x,f⟩ := L
    obtain ⟨u',b,y,h⟩ := R
    generalize he : 2*r*k = z
    rw [Nat.mul_assoc] at he
    subst z
    exact ⟨.fork J j g l' u',.fork e a b,congrArg₂ Shape.branch x y,
      fun v => ⟨v.1,v.2.1,f v.2.2.1,h v.2.2.2⟩⟩

def Aligned (S : Shape) (δ : ℝ) (J : Sector) (n : V → ℕ)
    (tag : β → Sector) (d : β → V → ℕ) (s : Tree β Unit) :=
  rootSector s = J ∧ labels tag s ∧ Ordered ambient s ∧
    ∀ v, ∃ l : Layout ambient J (n v), shape (plan l) = S ∧ Directed δ l ∧
      Indexed l tag (fun b => d b v) s

omit [Fintype V] in
/-- One template supplies all places. One cannot infer common tags from
a collection of separate existential bounds without this step. -/
theorem common_layout (sys : Joint T S δ J) (n : V → ℕ)
    (hd : ∀ v, 2^levels S ∣ n v) :
    ∃ (β : Type) (_ : Fintype β) (tag : β → Sector) (d : β → V → ℕ)
      (s : Tree β Unit), Aligned S δ J n tag d s := by
  obtain ⟨z,rz⟩ := (sys Unit (fun _ => ZMod 2) (fun _ => 2^levels S)
    (fun _ => by positivity) (fun _ => dvd_refl _)).1
  obtain ⟨t,x,h,_⟩ := rz ()
  obtain ⟨β,fβ,tag,m,s,a⟩ := indexing t
  obtain ⟨r,b,o⟩ := ordered_index a
  choose k hk using hd
  refine ⟨β,fβ,tag,fun i v => m i * k v,s,r,b,o,fun v => ?_⟩
  rw [hk v]
  obtain ⟨w,c,y,f⟩ := resize (δ := δ) a (k v)
  exact ⟨w,y.trans x,f h,c⟩

end
end Erdos366.JointGate
