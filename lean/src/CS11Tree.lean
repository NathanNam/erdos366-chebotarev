import CS11Cut
namespace Erdos366.TwoCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
variable {X Y ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {I : Sector} {H S : ℝ} {p : Path A B}
    {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {a₀ : β → ℝ}

def expense (ι : Type) [Fintype ι] (t : Tree β δ) (H S : ℝ) :=
  (nodes t : ℝ) * (2 * toll (Fintype.card ι) H S)

theorem expense_width (ι : Type) [Fintype ι] (t : Tree β δ) (H S : ℝ) :
    expense ι t H S = Erdos366.BaseChange.width ι t 1 H S / 4 := by
  unfold expense toll Erdos366.BaseChange.width allowance
  ring

def HasFloor {W : Type} [Finite W] (b : Family W) :=
  ∀ L, Holds (b L) (tap L 0 id)

/-- Work on the specified layout. Re-index every earlier reading as the
assignment grows, including all witnesses used by the left subtree. -/
theorem tree_account (h : Layout I S H F r x t p v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) :
    B.Typed (rootSector t) v ∧
    ∀ {b : Family X} {e : ℝ}, Account A b e → HasFloor b →
      Account B (fun L => p.body (b L) 1) (e + expense ι t H S) ∧
      HasFloor (fun L => p.body (b L) 1) := by
  induction h with
  | leaf =>
    refine ⟨hx.1,?_⟩
    intro b e hb hf
    simp only [expense,nodes,Nat.cast_zero,zero_mul,add_zero]
    exact ⟨hb,hf⟩
  | @node X Y Z _ _ _ _ _ _ A B C x l k J m g a p q v w r t _ _ hg _ il ik =>
    obtain ⟨tv,pl⟩ := il ht.2.2.1 hx.1
    obtain ⟨tw,pk⟩ := ik ht.2.2.2 (inputs_pull p hx.2)
    have ty := product_typed (F m) (inside ht.2.2.1) (inside ht.2.2.2)
      (tv.comp q.local_map) tw
    refine ⟨output_type C g.mid g.drop₁ J g.drop₂ ι g.r g.q,?_⟩
    intro b e hb hf
    obtain ⟨ac,hc⟩ := pl hb hf
    obtain ⟨ad,hd⟩ := pk ac hc
    have cost : e + expense ι (.node J m l k) H S =
        e + expense ι l H S + expense ι k H S + 2 * toll (Fintype.card ι) H S := by
      simp only [expense,nodes,Nat.cast_add,Nat.cast_one]
      ring
    rw [cost]
    exact ⟨pair_account ad ty hg,fun L => pair_floor (hd L) g (raw q (F m) v w) H⟩

end
end Erdos366.TwoCuts
