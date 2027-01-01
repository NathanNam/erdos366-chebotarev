import BK78Signal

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

variable {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {tag : β → Sector} {m : β → ℕ} {s : Tree β Unit}
    {g : ∀ b, A b → (ι → ℤ)} {readout : ∀ b, (ι → ℤ) → Letter F (m b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ Letter F N}
    {z : Input T F J n} {q : List (Fin n)} {h : ℝ} {c : Fin n → ℝ}

def Packs (u : Ultrafilter α) (g : ∀ b, A b → (ι → ℤ))
    (readout : ∀ b, (ι → ℤ) → Letter F (m b))
    (φ : ∀ _ : α, (ι → ℤ) →+ Letter F N) :=
  ∀ᶠ i in u, ∀ b a, φ i (g b a) = packIn F (m b) N (readout b (g b a) ())

def entries (code : Codes (k := fun _ : Unit => F) g (fun b _ => m b) readout)
    (φ : ∀ _ : α, (ι → ℤ) →+ Letter F N) : Table α F m N :=
  fun b i w => φ i (g b ((Equiv.ofBijective _ (code b)).symm w))

omit [Fintype F] [Fintype β] [Fintype ι] [∀ b, Fintype (A b)] in
theorem match_code (code : Codes (k := fun _ : Unit => F) g (fun b _ => m b) readout)
    (pad : Packs u g readout φ) : Matches u (entries code φ) := by
  filter_upwards [pad] with i hi
  intro b w
  let e := Equiv.ofBijective _ (code b)
  change φ i (g b (e.symm w)) = _
  rw [hi]
  exact congrArg (fun v => packIn F (m b) N (v ())) (e.apply_symm_apply w)

def bill (T : Series u) (tag : β → Sector) (I : Sector) (s : Tree β Unit)
    (code : Codes (k := fun _ : Unit => F) g (fun b _ => m b) readout)
    (φ : ∀ _ : α, (ι → ℤ) →+ Letter F N) (hn : n ≤ N) (q : List (Fin n))
    (h : ℝ) (c : Fin n → ℝ) (hc : ∀ j, c j ∈ Set.Icc (0:ℝ) 1) :=
  Erdos366.GuardShift.Quote T tag code I (fun _ _ => op F N)
    φ s (takeSlot F hn) q h c hc

end
end Erdos366.RecursiveGate
