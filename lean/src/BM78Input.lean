import BM78Tree
import BM78Warm

namespace Erdos366.SupplyGate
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
open Erdos366.JointGate Erdos366.GuardShift 
open Erdos366.FreshGate (ambient)
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ Δ : Ctx T P} {z H h δ : ℝ} {j : ∀ i, P i → ∀ b, Words F (d b)}

variable {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {out : ∀ b, (ι → ℤ) → Words F (d b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N}

omit [Fintype ι] [∀ b, Fintype (A b)] in
/-- Decode on the common set of agreement. At a padded coordinate
the entire projected input vanishes there, at every temperature. -/
theorem ready_inputs (code : Codes g d out) (pad : Pads u g out φ)
    (ext : (warm T tag F d |z| z).Ext Γ j) (pay : Paid Γ j H z) (v : V) (b : β) :
    Ready (canonical Γ) (tag b) (d b v) (|z|+H) z v
      (port Γ (pull (inputs φ (ports g) (fun _ => decode code)) j b)) := by
  intro i hi
  let X := coord (canonical Γ) v i
    (port Γ (pull (inputs φ (ports g) (fun _ => decode code)) j b))
  have eq : ∀ᶠ m in u, (fun w => atIndex (j m (Internal.World.generic Γ m w) b v) i) = X m := by
    filter_upwards [erase_code code pad] with m hm
    funext w
    let a := j m (Internal.World.generic Γ m w)
    change _ = getCoeff N (fun r (_ : Unit) => F r) v i ()
      (inputs φ (ports g) (fun _ => decode code) b m a)
    rw [← hm]
    simp only [getCoeff,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_left hi]
    rfl
  by_cases f : i < d b v
  · let t : Fin (d b v) := ⟨i,f⟩
    let x : ∀ m, P m → F v := fun m w => j m w b v t
    have a : ∀ᶠ m in u, port Γ x m = X m := by
      simp only [atIndex,dite_eq_left f] at eq
      exact eq
    have tx : (canonical Γ).Typed (tag b) (port Γ x) :=
      Internal.World.generic_typed (Γ := Γ) (x := x) (slot_typed ext b v t)
    have ax : (canonical Γ).At (up (tempAt (|z|+H) z (d b v) i)) (port Γ x) :=
      reflect_tap.mpr (pay b v t)
    exact ⟨tx.congr a,fun _ => ax.congr a,fun bad => (f.not_ge bad).elim⟩
  · have a : ∀ᶠ m in u, (0 : (canonical Γ).Val (fun _ => F v)) m = X m := by
      simp only [atIndex,dite_eq_right f] at eq
      exact eq
    have all (t : ℝ) : (canonical Γ).Has (Probe.tap (up t) : Probe T (tag b) (fun _ => F v))
        X := World.Has.congr World.has_zero a
    exact ⟨(all 0).typed,fun bad => (f bad).elim,fun _ t => (World.has_tap.mp (all t)).2⟩

end
end Erdos366.SupplyGate
