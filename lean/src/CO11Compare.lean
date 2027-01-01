import CO11Tree
import CO11Descent
namespace Erdos366.LinearGate
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice Erdos366.Projection
open Erdos366.MixedGate Erdos366.RemovalGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open scoped Classical
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u} {β : Type}
    {I J B C : Sector} {r H : ℝ} {t : Tree β Unit}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Γ : Ctx T P} {Δ : Ctx T Q}
    {j : ∀ i, Q i → P i} {F : Type} [CommRing F] [Finite F]

variable {x y : β → ∀ i, P i → F} {z w : ∀ i, P i → F}

omit [Finite F] in
theorem splice {W : World T} (p : F) {x x' y y' : W.Val (fun _ => F)}
    (oz : W.At (up r) (x-x')) (nz : W.At (up r) (y-y'))
    (ch : W.At (up r) (y'-timesBy W p x')) :
    W.At (up r) (y-timesBy W p x) := by
  have h := (nz.add ch).sub (oz.map (fun _ a => p*a))
  have e : y-y'+(y'-timesBy W p x')-(fun i s => p*((x-x') i s)) = y-timesBy W p x := by
    funext i a
    change y i a-y' i a+(y' i a-p*x' i a)-p*(x i a-x' i a) = y i a-p*x i a
    ring
  rwa [e] at h

theorem on_path (p : β → F) (ht : Ordered I t)
    (ox : Stocks Γ x t) (ny : Stocks Γ y t)
    (d : ∀ l, Γ.At (X := fun _ => F) (fun _ => up H)
      (fun i b => y l i b - p l*x l i b))
    (wo : Matches Γ I (times (fun _ => F)) x t r w)
    (zn : Matches Γ I (times (fun _ => F)) y t r z)
    (hr : 0 ≤ r) (bd : r*3^depth t ≤ H)
    (e : Γ.Ext Δ j) {v q : ∀ i, Q i → F}
    (a : Stable Δ I (times (fun _ => F)) (pull x j) t v)
    (b : Stable Δ I (times (fun _ => F)) (pull y j) t q) :
    Δ.At (X := fun _ => F) (fun _ => up r)
      (fun i s => z i (j i s) - weight p t*w i (j i s)) := by
  have ax := stocks_pull ox e
  have by' := stocks_pull ny e
  let X := fun n => port Δ (pull x j n)
  let Y := fun n => port Δ (pull y j n)
  have leaves (l : Tree β Unit) : Leaves (fun _ n => (canonical Δ).At (up H)
      (Y n - timesBy (canonical Δ) (p n) (X n))) l := by
    induction l with
    | leaf _ n => exact Internal.World.generic_at ((d n).ext e)
    | node _ _ _ _ il ik => exact ⟨il,ik⟩
  have h := circuit p ht (available ax) (available by') (leaves t)
    (w := port Δ v) (z := port Δ q)
    (a.2 Δ.ext_refl) (b.2 Δ.ext_refl) hr bd
  exact reflect_tap.mp (splice (weight p t) (wo e v a) (zn e q b) h)

/-- The runs are constructed on a common extension. Descent removes both. -/
theorem compared {d₀ : α → ℝ} (hd : Tendsto d₀ (u : Filter α) atTop)
    (p : β → F) (ht : Ordered I t)
    (ox : Stocks Γ x t) (ny : Stocks Γ y t)
    (d : ∀ l, Γ.At (X := fun _ => F) (fun _ => up H)
      (fun i b => y l i b - p l*x l i b))
    (wo : Matches Γ I (times (fun _ => F)) x t r w)
    (zn : Matches Γ I (times (fun _ => F)) y t r z)
    (hr : 0 ≤ r) (bd : r*3^depth t ≤ H) :
    Γ.At (X := fun _ => F) (fun _ => up r)
      (fun i s => z i s - weight p t*w i s) := by
  obtain ⟨Q,_,_,Δ,j,_,v,g,a⟩ := evaluate hd ht ox (times (fun _ => F))
  obtain ⟨U,_,_,Ω,k,_,q,f,b⟩ :=
    evaluate hd ht (stocks_pull ny (extends_free g)) (times (fun _ => F))
  apply descend (TapPrice.compose g f)
  exact on_path p ht ox ny d wo zn hr bd (extends_free (TapPrice.compose g f))
    (stable_pull (j := k) (z := pull x j) a (extends_free f)) b


end
end Erdos366.LinearGate
