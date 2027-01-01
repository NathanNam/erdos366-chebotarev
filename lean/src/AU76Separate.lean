import AU76Product
import AU76Choice

namespace Erdos366.Projection
open Erdos366.TapPrice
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

variable {κ β : Type} [Finite κ] {F : κ → α → Type} [∀ l i, Finite (F l i)]
    [∀ l i, Ring (F l i)] {t : Tree β Unit}
    {w : ∀ i, P i → Fibre F i} {z : β → ∀ i, P i → Fibre F i}

/-- Each coordinate can have its own internal gates. No shared
witnesses are required, only a common extended context. -/
def Together (Γ : Ctx T P) (I : Sector) (z : β → ∀ i, P i → Fibre F i)
    (t : Tree β Unit) (w : ∀ i, P i → Fibre F i) :=
  ∀ l, Stable Γ I (times (F l)) (leavesAt l z) t (coord l w)

theorem together_typed (hw : Together Γ I z t w) : Γ.Typed (rootSector t) w := by
  have h : ∀ᶠ i in (u : Filter α), ∀ l, (Γ.A i).Typed (rootSector t) (coord l w i) :=
    eventually_all.mpr fun l => (hw l).1.1
  exact h.mono fun _ hi _ _ e => funext fun l => hi l e

theorem together_match (ht : Ordered I t) (hz : Stocks Γ z t)
    (hw : Together Γ I z t w) (h : ℝ) : Matches Γ I (times (Fibre F)) z t h w := by
  intro Q _ _ Δ j e v y
  apply (World.at_pi (X := F)).mpr
  intro l
  exact realize_match ht (coordinate_stocks hz l) (hw l) h e _ (coordinates ht y l)

/-- A price defined entirely by evaluations in separate rings. -/
def Separate (Γ : Ctx T P) (I : Sector) (z : β → ∀ i, P i → Fibre F i)
    (t : Tree β Unit) (q : Schedule T P (Fibre F) (rootSector t) h) (r : Asymptotic u) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u) (v : ∀ i, Q i → Fibre F i),
    FreePath Γ Δ j b ∧ Together Δ I (pull z j) t v ∧ r = joint q Δ j v

theorem separate_iff {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (hz : Stocks Γ z t)
    {q : Schedule T P (Fibre F) (rootSector t) h} {r : Asymptotic u} :
    Separate Γ I z t q r ↔ ProjectedQuote Γ I (times (Fibre F)) z t q r := by
  constructor
  · rintro ⟨Q,_,_,Δ,j,b,v,p,y,rfl⟩
    obtain ⟨s,c⟩ := projected_exists hd ht hz (times (Fibre F)) q
    have e := extends_free p
    have f := projected_compare c e (exact_chain p) (together_typed y)
      (together_match ht (stocks_pull hz e) y h)
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp f)]
    exact c
  · rintro ⟨Q,_,_,Δ,j,b,v,p,y,rfl⟩
    exact ⟨Q,_,_,Δ,j,b,v,p,coordinates ht y,rfl⟩

end
end Erdos366.Projection
