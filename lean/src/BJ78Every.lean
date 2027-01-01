import BJ78Exact
import BJ78Alphabet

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
open Erdos366.FreshGate (ambient)
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {B C J : Sector} {h L R : ℝ}

/-- All padded codes, all full reading orders including repetitions,
and all admissible slot slopes share the exact same zero value. -/
def Every (T : Series u) (B C J : Sector) (F : Type) [Field F] [Fintype F]
    (n : ℕ) (h L R : ℝ) :=
  ∀ {N : ℕ} {ι : Type} [Fintype ι] {A : Bool → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {readout : Bool → (ι → ℤ) → Letter F n}
    {φ : ∀ _ : α, (ι → ℤ) →+ Letter F N}
    (code : Codes (k := fun _ : Unit => F) g (fun _ _ => n) readout),
    Padded u g readout φ → ∀ (hn : 2*n ≤ N) (q : List (Fin (2*n))), (∀ j, j ∈ q) →
    ∀ (s : Fin (2*n) → ℝ) (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1),
      let f := request T B C ambient J code φ hn q h s hs
      Origin f L ∧ ∀ p, f 0 p ↔ p = Asymptotic.const u R

theorem every_of_join {z : Input T F J (2*n)} (ho : Ordered ambient (tree B C J))
    (e : Joined ambient (atom T F B n) (atom T F C n) z)
    (a : charge z.ctx z.val h = Asymptotic.const u R) (lo : L ≤ R) :
    Every T B C J F n h L R := by
  intro N ι _ A _ g readout φ code pad hn q full s hs
  exact ⟨binary_origin code pad hn ho e full hs ((Asymptotic.const_le.mpr lo).trans a.ge),
    fun p => (binary_exact code pad hn ho e full hs p).trans (by rw [a])⟩

def exampleRequest (T : Series u) (B C J : Sector) (F : Type) [Field F] [Fintype F]
    (n : ℕ) (h : ℝ) :=
  request T B C ambient J (alphabet F n) (fun _ => enter F n (2*n)) le_rfl
    (List.ofFn id) h (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)

theorem attained (a : Every T B C J F n h L R) :
    exampleRequest T B C J F n h 0 (Asymptotic.const u R) := by
  have hpad : Padded u (basis F n) (fun _ => evaluateAt F n)
      (fun _ => enter F n (2*n)) := .of_forall fun _ _ _ => rfl
  exact ((a (alphabet F n) hpad le_rfl (List.ofFn id) (by simp) (fun _ => 0)
    (fun _ => ⟨le_rfl,zero_le_one⟩)).2 _).mpr rfl

end
end Erdos366.BinaryGate
