import BJ78Finish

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

variable {β γ ρ δ : Type} {I B : Sector} {n : ℕ}

def rename (f : β → γ) : Tree β δ → Tree γ δ
  | .leaf J b => .leaf J (f b)
  | .node J d l r => .node J d (rename f l) (rename f r)

def left (e : (β ⊕ γ) ≃ ρ) (b : β) := e (.inl b)
def right (e : (β ⊕ γ) ≃ ρ) (c : γ) := e (.inr c)

/-- Arbitrary bijections may be used at every fork. The two label sets
partition the words, including when the two subtrees have different depths. -/
inductive Indexed {I : Sector} : {J : Sector} → {n : ℕ} → Layout I J n →
    {β : Type} → (β → Sector) → (β → ℕ) → Tree β Unit → Prop
  | tip (B : Sector) (n : ℕ) (h : B ≤ I) :
      Indexed (.leaf B n h) (fun _ : Unit => B) (fun _ => n) (.leaf B ())
  | fork {B C J : Sector} {n : ℕ} {j : J ≤ I} {a : Erdos366.Nested.Shares B C J}
      {l : Layout I B n} {r : Layout I C n}
      {β γ ρ : Type} [Fintype β] [Fintype γ]
      {tag : ρ → Sector} {m : ρ → ℕ} {s : Tree β Unit} {t : Tree γ Unit}
      (e : (β ⊕ γ) ≃ ρ)
      (p : Indexed l (tag ∘ left e) (m ∘ left e) s)
      (q : Indexed r (tag ∘ right e) (m ∘ right e) t) :
      Indexed (.fork J j a l r) tag m (.node J () (rename (left e) s) (rename (right e) t))

theorem indexing (l : Layout I B n) :
    ∃ (β : Type) (_ : Fintype β) (tag : β → Sector) (m : β → ℕ) (r : Tree β Unit),
      Indexed l tag m r := by
  induction l with
  | leaf => exact ⟨Unit, inferInstance, _, _, _, .tip ..⟩
  | fork _ _ _ _ _ a b =>
    obtain ⟨β,_,f,u,s,h⟩ := a
    obtain ⟨γ,_,g,v,t,k⟩ := b
    exact ⟨β ⊕ γ, inferInstance, Sum.elim f g, Sum.elim u v, _,
      .fork (s := s) (t := t) (Equiv.refl _) h k⟩

end
end Erdos366.RecursiveGate
