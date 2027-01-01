import BL78Bundle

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

theorem family_iso {P Q : V → α → Type}
    [∀ v i, Finite (P v i)] [∀ v i, Nonempty (P v i)]
    [∀ v i, Finite (Q v i)] [∀ v i, Nonempty (Q v i)]
    {Γ : ∀ v, Ctx T (P v)} {Δ : ∀ v, Ctx T (Q v)}
    {e : ∀ v i, Q v i ≃ P v i} (a : ∀ v, (Γ v).Iso (Δ v) (e v)) :
    (Ctx.pi Γ).Iso (Ctx.pi Δ) (fun i => Equiv.piCongrRight (fun v => e v i)) := by
  constructor
  · filter_upwards [eventually_all.mpr (fun v => (a v).1)] with i hi
    intro B x y
    exact ⟨fun h v => (hi v B _ _).mp (h v),fun h v => (hi v B _ _).mpr (h v)⟩
  · filter_upwards [eventually_all.mpr (fun v => (a v).2)] with i hi
    simp only [Ctx.pi_b,Body.comap_sum,Body.comap_comap]
    apply Finset.sum_congr rfl
    intro v _
    rw [hi v,Body.comap_comap]
    rfl

abbrev Boards (F : V → Type) (d : β → V → ℕ) :=
  ∀ v, Board (F v) (fun b => d b v)

def distribute (F : V → Type) (d : β → V → ℕ) :
    (∀ b, Words F (d b)) ≃ Boards F d where
  toFun w v b _ := w b v
  invFun x b v := x v b ()
  left_inv _ := rfl
  right_inv _ := rfl

def desks (T : Series u) (F : V → Type) [∀ v, Field (F v)] [∀ v, Fintype (F v)]
    (tag : β → Sector) (d : β → V → ℕ) :=
  Ctx.pi (C := fun v _ => Board (F v) (fun b => d b v))
    (fun v => surface T (F v) tag (fun b => d b v))

theorem desks_iso (T : Series u) (F : V → Type) [∀ v, Field (F v)] [∀ v, Fintype (F v)]
    (tag : β → Sector) (d : β → V → ℕ) :
    (desks T F tag d).Iso (warm T tag F d |(0:ℝ)| 0) (fun _ => distribute F d) := by
  unfold desks surface warm
  simp only [abs_zero,up_zero,show (fun _ : α => (0 : Plane)) = 0 from rfl,
    Ctx.shift_zero,base_motion,base_product]
  refine ⟨.of_forall fun _ _ _ _ => ?_,.of_forall fun _ => ?_⟩
  · exact ⟨fun h v b _ j => h b v j, fun h b v j => h v b () j⟩
  · simp only [Ctx.base_b, Body.comap_tap]
    exact le_antisymm (Body.tap_mono _ _ fun _ _ h => (distribute F d).injective h)
      (Body.tap_mono _ _ fun _ _ h => congrArg (distribute F d) h)

end
end Erdos366.JointGate
