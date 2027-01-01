import AT76Node
import AT76Path

namespace Erdos366.TapPrice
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {β δ : Type} {t : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i} {z : β → ∀ i, P i → G i}

def pull {β : Type} (z : β → ∀ i, P i → G i) (j : ∀ i, Q i → P i) :=
  fun n i => z n i ∘ j i

def Stocks (Γ : Ctx T P) (z : β → ∀ i, P i → G i) (t : Tree β δ) :=
  Leaves (fun J n => Floor Γ J (z n)) t

/-- The selected output realizes the tree even after further extensions. -/
def Stable (Γ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, P i → G i) (t : Tree β δ) (x : ∀ i, P i → G i) :=
  Floor Γ (rootSector t) x ∧
  ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q}
    {j : ∀ i, Q i → P i}, Γ.Ext Δ j →
    Realizes (canonical Δ) I m (fun n => port Δ (pull z j n)) t (port Δ (fun i => x i ∘ j i))

omit [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] in
theorem stocks_pull (h : Stocks Γ z t) (e : Γ.Ext Δ j) : Stocks Δ (pull z j) t := by
  induction t with
  | leaf B n => exact floor_pull (x := z n) (I := B) h e
  | node _ _ _ _ ih ik => exact ⟨ih h.1,ik h.2⟩

theorem stable_pull (h : Stable Γ I m z t x) (e : Γ.Ext Δ j) :
    Stable Δ I m (pull z j) t (fun i => x i ∘ j i) := by
  refine ⟨floor_pull h.1 e,?_⟩
  intro D _ _ Ξ l k
  exact h.2 (e.trans k)

theorem available (h : Stocks Γ z t) :
    Available (canonical Γ) (fun n => port Γ (z n)) t := by
  induction t with
  | leaf B n => exact floor_has (x := z n) (I := B) h
  | node _ _ _ _ ih ik => exact ⟨ih h.1,ik h.2⟩

theorem port_comparison (ht : Ordered I t) (hz : Stocks Γ z t)
    (a : Stable Γ I m z t x) (b : Stable Γ I m z t y) (r : ℝ) :
    (canonical Γ).At (up r) (port Γ x - port Γ y) :=
  independent ht (available hz) (a.2 Γ.ext_refl) (b.2 Γ.ext_refl) r

end
end Erdos366.TapPrice
