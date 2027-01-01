import BL78Quote
import BL78Alphabet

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

open Erdos366.GuardShift
variable {l : ∀ v, Layout I J (n v)} {z : ∀ v, Input T (F v) J (n v)} {h L R : ℝ}

def full (n : V → ℕ) : List (Slot n) := Finset.univ.toList

def AllLists (T : Series u) (F : V → Type) [∀ v, Field (F v)] [∀ v, Fintype (F v)]
    (tag : β → Sector) (d : β → V → ℕ) (I : Sector) (s : Tree β Unit) (n : V → ℕ)
    (h L R : ℝ) :=
  (∀ {N : V → ℕ} {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {out : ∀ b, (ι → ℤ) → Words F (d b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N} (code : Codes g d out),
    Pads u g out φ → (∀ v, n v ≤ N v) → ∀ (q : List (Slot n)), (∀ k, k ∈ q) →
    ∀ (c : Slot n → ℝ) (hc : ∀ k, c k ∈ Set.Icc (0:ℝ) 1),
      let f := request T tag I s code φ q h c hc
      Origin f L ∧ ∀ p, f 0 p ↔ p = Asymptotic.const u R) ∧
  request T tag I s (alphabet F d) (fun _ => encode F d n) (full n)
    h (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩) 0 (Asymptotic.const u R)

theorem all_lists (hl : labels tag s) (ho : Ordered I s)
    (idx : ∀ v, Indexed (l v) tag (fun b => d b v) s)
    (made : ∀ v, Built T (F v) (l v) (z v))
    (a : charge (product z) (combinedAt z) h = Asymptotic.const u R) (lo : L ≤ R) :
    AllLists T F tag d I s n h L R := by
  constructor
  · intro N ι _ A _ g out φ code pad hn q cover c hc f
    have eq : ∀ p, f 0 p ↔ p = Asymptotic.const u R :=
      fun p => (joint_exact hl ho idx made code pad hn cover hc p).trans (by rw [a])
    exact ⟨fun p hp => (Asymptotic.const_le.mpr lo).trans ((eq p).mp hp).ge,eq⟩
  · exact (joint_exact hl ho idx made (alphabet F d) (padded F d n u) (fun _ => le_rfl)
      (q := full n) (by simp [full]) (c := fun _ => 0)
      (fun _ => ⟨le_rfl,zero_le_one⟩) _).mpr a.symm

end
end Erdos366.JointGate
