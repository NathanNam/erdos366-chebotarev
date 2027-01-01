import AR76Sum
import AR76Form

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X Y Z ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {I J : Sector} {H S s a : ℝ}
variable {t l k : Tree β δ} {m : δ} {F : δ → Law ι}
    {x : β → X → Vec ι} {a₀ : β → ℝ} {p : Path A B} {q : Path B C}
    {v : Y → Vec ι} {w : Z → Vec ι}

def Built (A : Env X) (I : Sector) (S H : ℝ) (F : δ → Law ι)
    (a₀ : β → ℝ) (x : β → X → Vec ι) (t : Tree β δ) :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (p : Path A B)
    (v : Y → Vec ι), Form I S H F x t p v ∧ B.Typed (rootSector t) v ∧
      (∀ y, Bound (sizeCost S F a₀ t) (v y)) ∧
      Priced S H x t p v ∧ Observed I H F x t p v

theorem construct (F : δ → Law ι) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) : Built A I S H F a₀ x t := by
  induction t generalizing X with
  | leaf D n =>
    refine ⟨X,_,_,A,stay A,x n,Form.leaf x D n,hx.1,hx.2.2,?_,?_⟩
    · intro L b hb hu s _
      rw [nodes, Nat.cast_zero,zero_mul]
      exact ⟨base_regular hb,hu⟩
    · intro α u T W s hs z hz G _ _ φ f hf
      rfl
  | node J m l k il ik =>
    obtain ⟨Y,_,_,B,p,v,fl,tv,sv,pl,ol⟩ := il ht.2.2.1 hx.1
    obtain ⟨Z,_,_,C,q,w,fk,tw,sw,pk,ok⟩ := ik ht.2.2.2 (inputs_pull p hx.2)
    obtain ⟨c,ec,hc,hm⟩ := mass_exists (F m)
    subst c
    have ty := product_typed (F m) (inside ht.2.2.1) (inside ht.2.2.2)
      (tv.comp q.local_map) tw
    let a := sizeCost S F a₀ l + sizeCost S F a₀ k +
      Real.log (1 + ∑ j, rowMass (F m) j)
    have ha : 0 ≤ a := add_nonneg (add_nonneg (size_nonneg F hS hx.1) (size_nonneg F hS hx.2)) hc
    obtain ⟨g,hg⟩ := plan_exists (inside ht.2.2.1) (inside ht.2.2.2) ht.2.1 ha hS hH
    have hv : ∀ z, Bound a (raw q (F m) v w z) :=
      fun z => grow hm (sv (q.back z)) (sw z)
    refine ⟨Stage g Z ι,_,_,env g C J ι,attachNode p q g J (F m) v w H,output,
      Form.node fl fk hg hv,output_type C g.mid g.drop₁ J g.drop₂ ι g.r g.q,?_,
      price_node hg hH hS ht tv tw hv pl pk,observe_node hg hH ty ol ok⟩
    intro z
    rw [sizeCost]
    exact Nested.size hg.2.2.2.2.1 z

end
end Erdos366.QuotientTerm
