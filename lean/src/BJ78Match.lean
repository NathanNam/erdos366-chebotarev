import BJ78Stable

namespace Erdos366.BinaryGate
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.VectorGate

variable {P D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {G H : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    {β δ κ : Type} [Finite κ]
    {F : κ → α → Type} [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]

/-- A realized stable output with all coordinates agreeing on the same
isomorphism. There is no comparison of increments in this condition. -/
def Aligned (Γ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (x : β → ∀ i, P i → G i) (r : Tree β δ) (π : ∀ j i, G i →+ F j i)
    (Ξ : Ctx T D) (y : ∀ i, D i → ∀ j, F j i) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Λ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u) (v : ∀ i, Q i → G i)
    (d : ∀ i, Q i ≃ D i),
    FreePath Γ Λ j b ∧ Stable Λ I m (pull x j) r v ∧ Ξ.Iso Λ d ∧
      ∀ i w a, π a i (v i w) = y i (d i w) a

variable {Γ : Ctx T P} {I : Sector} {m : δ → ∀ i, G i →+ G i →+ G i}
    {x : β → ∀ i, P i → G i} {r : Tree β δ} {π : ∀ j i, G i →+ F j i}
    {Ξ : Ctx T D} {y : ∀ i, D i → ∀ j, F j i}

theorem witness (a : Aligned Γ I m x r π Ξ y) :
    Witness Γ I m x r π Ξ y := by
  obtain ⟨Q,_,_,Λ,j,b,v,d,p,w,h,e⟩ := a
  refine ⟨Q,_,_,Λ,j,b,v,p,w,_,_,_,_,_,_,Λ,Ξ,fun _ => id,fun _ => id,
    0,0,_,.start,.start,h.symm,?_⟩
  filter_upwards with i
  intro l t he
  funext k
  have eq := congrFun he k
  exact (by simpa using ((e i ((d i).symm l) k).symm.trans
    (eq.trans (e i ((d i).symm t) k))))

end
end Erdos366.BinaryGate
