import BK78Pair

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

open Erdos366.TapPrice Erdos366.BinaryGate
variable {P Q D E X Y Z R : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D} {Ω : Ctx T E}
    {U : Ctx T X} {V : Ctx T Y} {W : Ctx T Z} {H : Ctx T R}
    {j : ∀ i, Q i → P i} {k : ∀ i, E i → D i} {b c d : Asymptotic u}
    {s : ∀ i, R i ≃ (P i × D i)} {m : ∀ i, Z i → X i × Y i}
    {e : ∀ i, Q i ≃ X i} {f : ∀ i, E i ≃ Y i}

/-- One path with two commutative squares. The same projections give
extensions for reusing the child runs and exact child inputs to the join. -/
theorem route (p : FreePath Γ Δ j b) (q : FreePath Ξ Ω k c)
    (a : U.Iso Δ e) (o : V.Iso Ω f) (w : (Γ.prod Ξ).Iso H s)
    (t : FreePath (U.prod V) W m d) :
    ∃ (A : α → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Nonempty (A i))
      (Λ : Ctx T A) (l : ∀ i, A i → R i) (g : ∀ i, A i ≃ Z i)
      (v : ∀ i, A i → Q i) (r : ∀ i, A i → E i),
      FreePath H Λ l (b+c+d) ∧ W.Iso Λ g ∧ Δ.Ext Λ v ∧ Ω.Ext Λ r ∧
      (∀ i x, s i (l i x) = (j i (v i x), k i (r i x))) ∧
      (∀ i x, m i (g i x) = (e i (v i x), f i (r i x))) := by
  obtain ⟨A,_,_,Λ,l,h,P₀,u₀,g⟩ := together p q
  obtain ⟨D,_,_,Φ,n,y,P₁,u₁,g₁⟩ := lift_path P₀ w
  have h₁ := u₀.trans u₁
  obtain ⟨L,_,_,Ψ,r,z,P₂,u₂,g₂⟩ := lift_path t ((paired a o).trans h₁)
  have h₂ := h₁.ext.trans (extends_free P₂)
  refine ⟨_,_,_,_,_,_,_,_,compose P₁ P₂,u₂,(Δ.prod_ext_left Ω).trans h₂,
    (Δ.prod_ext_right Ω).trans h₂,?_,fun i x => (g₂ i x).symm⟩
  intro i x
  exact (g₁ i (r i x)).trans (g i (y i (r i x)))

end
end Erdos366.RecursiveGate
