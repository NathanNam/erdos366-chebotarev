import BM78Fee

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

open Erdos366.TapPrice Erdos366.Literal 
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ Δ : Ctx T P} {I : Sector} {a h : ℝ}

open Erdos366.VectorGate

theorem larger (e : Γ.Ext Δ (fun _ => id)) (a : Γ.A = Δ.A) : Γ.price ≤ Δ.price := by
  apply Ctx.price_mono a
  filter_upwards [e.more] with i hi
  obtain ⟨d,hd⟩ := hi
  rw [hd,Body.comap_id]
  exact Body.le_add ..

theorem list_cost (e : Γ.Ext Δ (fun _ => id)) (a : Γ.A = Δ.A)
    (L : List (Request T P)) (p : ∀ r ∈ L, Δ.Supplies r.probe r.port) :
    sequential L Γ (fun _ => id) ≤ Δ.price - Γ.price := by
  by_cases h : L = []
  · subst L
    rw [sequential]
    exact sub_nonneg.mpr (larger e a)
  obtain ⟨b,hb⟩ := collect L h
  have f : Δ.Supplies b.probe b.port := (hb Δ (fun _ => id)).2.mpr p
  have g : (Γ.att b.probe b.port).price ≤ (Δ.att b.probe b.port).price := by
    apply larger (e.att b.probe b.port)
    funext i
    simp only [Ctx.att_A,a]
  rw [(hb Γ (fun _ => id)).1]
  change Γ.inc b.probe b.port ≤ _
  have t := f.inc
  rw [Ctx.inc,sub_right_comm,sub_eq_zero] at t
  rw [Ctx.inc,sub_right_comm,← t]
  exact sub_le_sub (sub_le_sub g le_rfl) le_rfl

end
end Erdos366.SupplyGate
