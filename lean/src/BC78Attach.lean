import BC78Digits

namespace Erdos366.GateExpansion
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I J B C : Sector} {H : ℝ}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {Γ : Ctx T P} {x : ∀ i, P i → G i}

/-- The same output remains a fragment in every further extension. -/
def Follows (Γ : Ctx T P) (I J : Sector) (x y : ∀ i, P i → G i) :=
  Floor Γ J y ∧ ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i}, Γ.Ext Δ j →
    Fragment (canonical Δ) I J (port Δ (fun i => x i ∘ j i)) (port Δ (fun i => y i ∘ j i))

theorem follows_pull {Δ : Ctx T Q} {j : ∀ i, Q i → P i} {y : ∀ i, P i → G i}
    (h : Follows Γ I J x y) (a : Γ.Ext Δ j) :
    Follows Δ I J (fun i => x i ∘ j i) (fun i => y i ∘ j i) := by
  refine ⟨floor_pull h.1 a,?_⟩
  intro _ _ _ _ _ b
  exact h.2 (a.trans b)

theorem attach_one {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (j : J ≤ I) (hx : Floor Γ I x) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (l : ∀ i, Q i → P i) (b : Asymptotic u) (y : ∀ i, Q i → G i),
      FreePath Γ Δ l b ∧ Follows Δ I J (fun i => x i ∘ l i) y := by
  have a := chip_free (d := d) j hx
  obtain ⟨f,e⟩ := node_floor (d := d) Γ x I J
  refine ⟨_,_,_,_,_,_,_,.push .start a,f,?_⟩
  intro Q _ _ Δ l v
  let z := fun i q => x i (l i q).1
  let y := fun i => get P T G I J d i ∘ l i
  exact fragment_port (x := z) (y := y) hd j (floor_pull f v)
    (hx.1.ext ((Γ.att_ext _ x).trans v)) (e.ext v)

end
end Erdos366.GateExpansion
