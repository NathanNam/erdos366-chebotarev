import BK78Quote
import BK78Alphabet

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

open Erdos366.GuardShift (Origin)
variable {tag : β → Sector} {m : β → ℕ} {s : Tree β Unit} {h L R : ℝ}

/-- A single price for all admissible integer codes and complete lists.
The second clause supplies an explicit list and code at which it is paid. -/
def Complete (T : Series u) (F : Type) [Field F] [Fintype F]
    (tag : β → Sector) (m : β → ℕ) (I : Sector) (s : Tree β Unit) (n : ℕ)
    (h L R : ℝ) :=
  (∀ {N : ℕ} {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {readout : ∀ b, (ι → ℤ) → Letter F (m b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ Letter F N}
    (code : Codes (k := fun _ : Unit => F) g (fun b _ => m b) readout),
    Packs u g readout φ → ∀ (hn : n ≤ N) (q : List (Fin n)), (∀ j, j ∈ q) →
    ∀ (c : Fin n → ℝ) (hc : ∀ j, c j ∈ Set.Icc (0:ℝ) 1),
      let f := bill T tag I s code φ hn q h c hc
      Origin f L ∧ ∀ p, f 0 p ↔ p = Asymptotic.const u R) ∧
  bill T tag I s (fullCode F m) (fun _ => assemble F m n) le_rfl (List.ofFn id)
    h (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩) 0 (Asymptotic.const u R)

theorem complete_of_built {l : Layout I J n} {z : Input T F J n}
    (idx : Indexed l tag m s) (made : Built T F l z)
    (a : charge z.ctx z.val h = Asymptotic.const u R) (lo : L ≤ R) :
    Complete T F tag m I s n h L R := by
  constructor
  · intro N ι _ A _ g readout φ code pad hn q all c hc f
    have e : ∀ p, f 0 p ↔ p = Asymptotic.const u R :=
      fun p => (tree_exact idx made code pad hn all hc p).trans (by rw [a])
    exact ⟨fun p hp => (Asymptotic.const_le.mpr lo).trans ((e p).mp hp).ge,e⟩
  · exact (tree_exact idx made (fullCode F m) (full_pad F m n u) le_rfl
      (q := List.ofFn id) (by simp) (c := fun _ => 0)
        (fun _ => ⟨le_rfl,zero_le_one⟩) _).mpr a.symm

end
end Erdos366.RecursiveGate
