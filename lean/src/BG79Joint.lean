import BG79Triple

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

/-- In a triple product, a reading of the difference suffices to switch
outputs. Charge its capacity once, retain the original input price once. -/
theorem switch (Δ : Ctx T Q) (Ξ : Ctx T R) (D : Raw T Y) (A : Raw T G)
    (y : ∀ i, Q i → Y i) (w : ∀ i, R i → Y i)
    (z : ∀ i, Q i × R i → G i) (v : ∀ i, R i → G i) (c : Asymptotic u)
    (hu : ((Δ.prod Ξ).att A z).inc D (fun i t => y i t.1.1 - w i t.1.2) ≤ c)
    (hs : ((Δ.prod Ξ).att D (fun i t => y i t.1 - w i t.2)).Supplies A
      ((fun i t => z i t.1) - (fun i t => v i t.1.2))) :
    Ξ.inc A v + Δ.inc D y ≤ (Δ.prod Ξ).inc A z + c := by
  have e := difference hs (Ctx.ext_refl _)
  calc
    _ ≤ (Δ.prod Ξ).inc A (fun i t => v i t.2) +
        ((Δ.prod Ξ).att A (fun i t => v i t.2)).inc D (fun i t => y i t.1.1 - w i t.1.2) :=
      add_le_add (Δ.inc_prod_right Ξ A v).symm.le (retain Δ Ξ D A y w v)
    _ = _ := (Δ.prod Ξ).inc_swap A D (fun i t => v i t.2) (fun i t => y i t.1 - w i t.2)
    _ = (Δ.prod Ξ).inc D (fun i t => y i t.1 - w i t.2) +
        ((Δ.prod Ξ).att D (fun i t => y i t.1 - w i t.2)).inc A (fun i t => z i t.1) :=
      congrArg (_ + ·) e.symm
    _ = _ := ((Δ.prod Ξ).inc_swap A D z (fun i t => y i t.1 - w i t.2)).symm
    _ ≤ _ := add_le_add le_rfl hu

end
end Erdos366.ReplaceGate
