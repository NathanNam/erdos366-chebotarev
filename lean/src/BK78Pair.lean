import BK78Paths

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

open Erdos366.TapPrice
variable {P Q D E : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D} {Ω : Ctx T E}
    {j : ∀ i, Q i ≃ P i} {k : ∀ i, E i ≃ D i}

/-- Combine terminal identifications before lifting the parent path. -/
theorem paired (a : Γ.Iso Δ j) (b : Ξ.Iso Ω k) :
    (Γ.prod Ξ).Iso (Δ.prod Ω) (fun i => Equiv.prodCongr (j i) (k i)) where
  env := by
    filter_upwards [a.env,b.env] with i h w
    exact fun I x y => and_congr (h I x.1 y.1) (w I x.2 y.2)
  body := by
    filter_upwards [a.body,b.body] with i h w
    simp only [Ctx.prod_b,h,w,Body.comap_add,Body.comap_comap]
    rfl

end
end Erdos366.RecursiveGate
