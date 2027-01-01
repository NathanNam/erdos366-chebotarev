import BK78Words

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

abbrev Table (α F : Type) {β : Type} (m : β → ℕ) (N : ℕ) :=
  ∀ b, α → Letter F (m b) → Letter F N

def wires {m : β → ℕ} (x : Table α F m N) (b : β) (i : α) (w : Board F m) :=
  x b i (w b)

def Matches (u : Ultrafilter α) {m : β → ℕ} (x : Table α F m N) :=
  ∀ᶠ i in u, ∀ b w, x b i w = packIn F (m b) N (w ())

/-- The stable run is literal at every index. The agreement with the
padded vector is eventual, as it must be for an eventual alphabet law. -/
def Tracks (tag : β → Sector) {m : β → ℕ} (x : Table α F m N)
    (I : Sector) (r : Tree β Unit) (z : Input T F J n) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Λ : Ctx T Q) (j : ∀ i, Q i → Board F m) (b : Asymptotic u)
    (v : ∀ i, Q i → Letter F N) (d : ∀ i, Q i ≃ z.P i),
    FreePath (surface T F tag m) Λ j b ∧
    Stable Λ I (fun (_ : Unit) _ => op F N) (pull (wires x) j) r v ∧
    z.ctx.Iso Λ d ∧ ∀ᶠ i in u, ∀ w, v i w = packIn F n N (z.val i (d i w))

theorem tip_tracks {x : Table α F (fun _ : Unit => n) N} (ok : Matches u x) :
    Tracks (fun _ => B) x I (.leaf B ()) (atom T F B n) := by
  have e := single T F B n
  have a := floor_pull (factor_floor T B n F) e.ext
  refine ⟨_,_,_,_,fun _ => id,0,wires x (),_,.start,⟨⟨?_,?_⟩,?_⟩,e,?_⟩
  · filter_upwards [a.1] with i hi
    intro w v le
    exact congrArg (x () i) (funext fun _ => hi le)
  · exact a.2.map (fun i v => x () i (fun _ => v))
  · intro Q _ _ Λ l k
    rfl
  · filter_upwards [ok] with i hi
    exact fun w => hi () (w ())

end
end Erdos366.RecursiveGate
