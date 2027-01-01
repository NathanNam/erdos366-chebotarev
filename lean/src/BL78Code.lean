import BL78Family
import BL78Change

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

def erase (F : V → Type) [∀ v, Field (F v)] (N : V → ℕ) :
    Rows F N →+ RawRows F N where
  toFun x v := x v ()
  map_zero' := rfl
  map_add' _ _ := rfl

def cross (F : V → Type) [∀ v, Field (F v)] (N : V → ℕ) (_ : Unit) (_ : α) :=
  coeffProduct N (fun v (_ : Unit) => F v) ()

omit [∀ v, Fintype (F v)] in
theorem erase_mul (k : Unit) (i : α) (x y : Rows F N) :
    erase F N (multiplyAt (along F N) k i x y) =
      cross F N k i (erase F N x) (erase F N y) := rfl

variable {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {out : ∀ b, (ι → ℤ) → Words F (d b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N}

def Pads (u : Ultrafilter α) (g : ∀ b, A b → (ι → ℤ))
    (out : ∀ b, (ι → ℤ) → Words F (d b))
    (φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N) :=
  ∀ᶠ i in u, ∀ b a v, φ i (g b a) v =
    packIn (F v) (d b v) (N v) (out b (g b a) v) ()

omit [Fintype V] [Fintype β] [∀ v, Fintype (F v)] [Fintype ι] [∀ b, Fintype (A b)] in
theorem erase_code (code : Codes g d out) (pad : Pads u g out φ) :
    ∀ᶠ i in u, ∀ b w, erase F N (feed F d N b i (distribute F d w)) =
      inputs φ (ports g) (fun _ => decode code) b i w := by
  filter_upwards [pad] with i hi
  intro b w
  let e := Equiv.ofBijective _ (code b)
  funext v
  change packIn (F v) (d b v) (N v) (w b v) () = φ i (g b (e.symm (w b))) v
  rw [hi]
  exact congrArg (fun r => packIn (F v) (d b v) (N v) (r v) ()) (e.apply_symm_apply (w b)).symm

end
end Erdos366.JointGate
