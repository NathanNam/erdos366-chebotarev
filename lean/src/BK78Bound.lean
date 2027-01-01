import BK78Every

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
    {β γ ρ : Type} [Fintype β] [Fintype γ] [Fintype ρ]

open Erdos366.VectorGate Erdos366.FreshGate
variable {d : ℝ} {S : Shape}

/-- Normalize at one place. For a given layout, choose the price before
the labelling, the code, the ambient length and the reading list. -/
def Reading (T : Series u) (F : Type) [Field F] [Fintype F] (S : Shape) (d : ℝ)
    (l : Layout ambient J n) :=
  (∃ (β : Type) (_ : Fintype β) (tag : β → Sector) (m : β → ℕ) (s : Tree β Unit),
      Indexed l tag m s) ∧
  ∀ (h b e w a : ℝ), 0 ≤ h → 0 < b → 0 < a →
    (n:ℝ) * Real.log (Nat.card F) = b*e*w → a*b ≤ n →
    ∃ y : ℝ, h*e*w*(1-rate S d (a*b)) ≤ y ∧ y ≤ h*e*w ∧
      ∀ (β : Type) [Fintype β] (tag : β → Sector) (m : β → ℕ) (s : Tree β Unit),
        Indexed l tag m s →
        Complete T F tag m ambient s n h (b*J.mass*(h*e*w*(1-rate S d (a*b)))) (b*J.mass*y)

theorem bound {l : Layout ambient J n} {z : Input T F J n}
    (made : Built T F l z)
    (a : Normalized (F := fun _ : Unit => F) (n := fun _ => n) S d (singlePlace z)) :
    Reading T F S d l := by
  refine ⟨indexing l,?_⟩
  intro h b e w c hh hb hc eq len
  obtain ⟨y,_,x,lo,hi⟩ := a h b e w c hh hb hc
    (by simpa [size] using eq) (fun _ => len)
  refine ⟨y,lo,hi,?_⟩
  intro β _ tag m s idx
  exact complete_of_built idx made ((single_charge z h).symm.trans x)
    (mul_le_mul_of_nonneg_left lo (mul_pos hb J.mass_pos).le)

def AllTrees (T : Series u) (S : Shape) (d : ℝ) (J : Sector) :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), 0 < n → 2^levels S ∣ n →
    (∃ l : Layout ambient J n, shape (plan l) = S ∧ Directed d l) ∧
    ∀ l : Layout ambient J n, shape (plan l) = S → Directed d l → Reading T F S d l

theorem all_trees {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (sys : Joint T S d J) : AllTrees T S d J := by
  intro F _ _ n hn hd
  obtain ⟨⟨z,rz⟩,w⟩ := sys Unit (fun _ => F) (fun _ => n) (fun _ => hn) (fun _ => hd)
  obtain ⟨t,a,b,_⟩ := rz ()
  refine ⟨⟨t,a,b⟩,?_⟩
  intro l hl dl
  obtain ⟨y,made⟩ := construct T F hc l
  exact bound made (w (singlePlace y) (fun _ => ⟨l,hl,dl,made⟩)).2.1

end
end Erdos366.RecursiveGate
