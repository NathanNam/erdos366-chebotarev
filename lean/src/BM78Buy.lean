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

/-- Raise all input slots in a single extension, charging each exactly
once in the upper bound. The slot types can depend on the index. -/
theorem purchase {ι : Type} {K : ι → Type} [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)]
    {a : ι → ℝ} {tag : ι → Sector} {x : ∀ j i, P i → K j}
    (tx : ∀ j, Γ.Typed (X := fun _ => K j) (tag j) (x j))
    (hx : ∀ j, Γ.At (X := fun _ => K j) (fun _ => up (a j)) (x j))
    (ha : ∀ j, 0 ≤ a j) (hh : 0 ≤ h) (L : Finset ι) :
    ∃ Δ : Ctx T P, Γ.Ext Δ (fun _ => id) ∧ Γ.A = Δ.A ∧
      Δ.price - Γ.price ≤ Asymptotic.const u
        ((∑ j ∈ L, (tag j).mass * Real.log (Fintype.card (K j))) * h) ∧
      ∀ j ∈ L, Δ.At (X := fun _ => K j) (fun _ => up (a j+h)) (x j) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨Γ,Γ.ext_refl,rfl,by simp,by simp⟩
  | @insert j L hj ih =>
    obtain ⟨Δ,e,b,c,d⟩ := ih
    have f := raise_ext Δ (a j+h) (x j)
    refine ⟨_,e.trans f,b,?_,?_⟩
    · have g := one_fee (K := K j) (x := x j) ((tx j).ext e) ((hx j).ext e) (ha j) hh
      rw [Finset.sum_insert hj,add_mul,map_add,mul_right_comm _ _ h]
      exact (sub_add_sub_cancel _ Δ.price _).symm.le.trans (add_le_add g c)
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|m
      · exact raise_at _ _ _
      · exact (d _ m).ext f

end
end Erdos366.SupplyGate
