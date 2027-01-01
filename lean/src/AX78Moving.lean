import AW78Packet


namespace Erdos366.DigitMotion
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket

variable {α β V : Type} {u : Ultrafilter α} {T : Series u}
    [Fintype β] [Fintype V] {A : β → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}

def level {m : ℕ} (j : Fin m) (z : ℝ) := -(j.val : ℝ) * z / m

def single (T : Series u) (J : Sector) (K : Type) [Finite K] [Nonempty K]
    (h : ℝ) : Ctx T (fun _ => K) where
  A _ := Env.atom J K
  b i := Body.tap (T.lab i) (up h) id
  sep := .of_forall fun _ => Body.sep_tap _

/-- The only input bodies are the moving single digits. -/
def motion (T : Series u) (tag : β → Sector) (k : V → Type)
    [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] (d : β → V → ℕ) (z : ℝ) :
    Ctx T (fun _ => ∀ n, Words k (d n)) :=
  Ctx.pi (C := fun n _ => Words k (d n)) fun n =>
    Ctx.pi (C := fun v _ => Fin (d n v) → k v) fun v =>
      Ctx.pi (C := fun (_ : Fin (d n v)) _ => k v) fun j =>
        single T (tag n) (k v) (level j z)

def letters (T : Series u) (tag : β → Sector) (A : β → Type)
    [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] :=
  Ctx.base T (X := fun _ => ∀ n, A n) (fun _ => background A tag)

theorem at_zero (T : Series u) (J : Sector) (K : Type) [Finite K] [Nonempty K]
    {m : ℕ} (j : Fin m) :
    single T J K (level j 0) = Ctx.base T (X := fun _ => K) (fun _ => Env.atom J K) := by
  apply Ctx.ext
  · rfl
  funext i
  simp [single, level]

end
end Erdos366.DigitMotion
