import BF79Finish

namespace Erdos366.ReplaceGate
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
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.GateExpansion
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q R : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T R}
    {X Y G : α → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : ∀ i, P i → X i} {y : ∀ i, Q i → Y i} {w : ∀ i, R i → Y i}
    {I B J C : Sector} {a h : ℝ}

def shuffle (P Q R : Type) : (Q × (P × R)) ≃ ((P × Q) × R) :=
  ⟨fun z => ((z.2.1,z.1),z.2.2),fun z => (z.1.2,z.1.1,z.2),fun _ => rfl,fun _ => rfl⟩

theorem regroup (Γ : Ctx T P) (Δ : Ctx T Q) (Ξ : Ctx T R) :
    ((Γ.prod Δ).prod Ξ).Iso (Δ.prod (Γ.prod Ξ)) (fun i => shuffle (P i) (Q i) (R i)) where
  env := Eventually.of_forall fun _ _ _ _ => ⟨fun ⟨v,u,w⟩ => ⟨⟨u,v⟩,w⟩,
    fun ⟨⟨u,v⟩,w⟩ => ⟨v,u,w⟩⟩
  body := Eventually.of_forall fun _ => by
    simp only [Ctx.prod_b,Body.comap_add,Body.comap_comap]
    rw [add_left_comm,← add_assoc]
    rfl

theorem first_two (Γ : Ctx T P) (Δ : Ctx T Q) (Ξ : Ctx T R) (A : Raw T G)
    (f : ∀ i, P i × Q i → G i) :
    (Δ.prod (Γ.prod Ξ)).inc A (fun i z => f i (z.2.1,z.1)) = (Γ.prod Δ).inc A f :=
  ((regroup Γ Δ Ξ).inc A (fun i z => f i z.1)).trans (Ctx.inc_prod_left ..)

/-- A difference demanded after the right-factor reading retains at least
the cost of its left summand in isolation. -/
theorem retain (Δ : Ctx T Q) (Ξ : Ctx T R) (D : Raw T Y) (A : Raw T G)
    (y : ∀ i, Q i → Y i) (w : ∀ i, R i → Y i) (z : ∀ i, R i → G i) :
    Δ.inc D y ≤ ((Δ.prod Ξ).att A (fun i t => z i t.2)).inc D
      (fun i t => y i t.1.1 - w i t.1.2) := by
  have e := Δ.inc_le_inc_add (Ξ.att A z) D y (fun i r => - w i r.1)
  have iso := (Δ.prod_att_right Ξ A z).inc D
    (fun i t => y i t.1 + -w i t.2.1)
  simp only [sub_eq_add_neg]
  exact e.trans_eq iso.symm

end
end Erdos366.ReplaceGate
