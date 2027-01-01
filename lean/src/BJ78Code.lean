import BJ78Join
import BJ78Price

namespace Erdos366.BinaryGate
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

open Erdos366.TapPrice Erdos366.DigitMotion Erdos366.RawPacket
open Erdos366.QuotientTerm Erdos366.VectorGate
open Erdos366.GuardShift (Origin)
variable {F : Type} [Field F] [Fintype F] {n N : ℕ} {B C I J : Sector}
    {ι : Type} [Fintype ι] {A : Bool → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {readout : Bool → (ι → ℤ) → Letter F n}
    {φ : ∀ _ : α, (ι → ℤ) →+ Letter F N}
    {z : Input T F J (2*n)} {s : Fin (2*n) → ℝ} {q : List (Fin (2*n))} {h : ℝ}

def Padded (u : Ultrafilter α) (g : ∀ b, A b → (ι → ℤ))
    (readout : Bool → (ι → ℤ) → Letter F n)
    (φ : ∀ _ : α, (ι → ℤ) →+ Letter F N) :=
  ∀ᶠ i in u, ∀ b a, φ i (g b a) = packIn F n N (readout b (g b a) ())

omit [Fintype ι] [∀ b, Fintype (A b)] in
theorem code_alignment (code : Codes (k := fun _ : Unit => F) g (fun _ _ => n) readout)
    (pad : Padded u g readout φ) (hn : 2*n ≤ N)
    (j : J ≤ I) (join : Joined I (atom T F B n) (atom T F C n) z) :
    Aligned (warm T (sectorOf B C) (fun _ : Unit => F) (fun _ _ => n) |(0:ℝ)| 0)
      I (fun (_ : Unit) _ => op F N) (inputs φ (ports g) (fun _ => decode code))
      (tree B C J) (takeSlot F hn) z.ctx z.val := by
  apply join_aligned hn j join
  filter_upwards [pad] with i hi
  intro b w
  let e := Equiv.ofBijective _ (code b)
  change φ i (g b (e.symm (w b))) = _
  rw [hi]
  exact congrArg (fun v => packIn F n N (v ())) (e.apply_symm_apply (w b))

def request (T : Series u) (B C I J : Sector)
    (code : Codes (k := fun _ : Unit => F) g (fun _ _ => n) readout)
    (φ : ∀ _ : α, (ι → ℤ) →+ Letter F N) (hn : 2*n ≤ N) (q : List (Fin (2*n)))
    (h : ℝ) (s : Fin (2*n) → ℝ) (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1) :=
  Erdos366.GuardShift.Quote T (sectorOf B C) code I (fun _ _ => op F N)
    φ (tree B C J) (takeSlot F hn) q h s hs

end
end Erdos366.BinaryGate
