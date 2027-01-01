import SK1552Build

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped BigOperators NNRat NumberField
set_option maxHeartbeats 800000

variable {X Y Z ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype Z] [Nonempty Z] [Fintype ι] [DecidableEq ι]
  {A : Env X} {B : Env Y} {I : Sector} {H S₀ : ℝ}

def uniform1764 (p : Y → X) : Prop := ∀ F : X → ℝ, (𝔼 y, F (p y)) = 𝔼 x, F x

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem compose1764 {p : Y → X} {q : Z → Y} (hp : uniform1764 p) (hq : uniform1764 q) :
    uniform1764 (p ∘ q) := by
  intro F
  exact (hq (fun y => F (p y))).trans (hp F)

omit [Nonempty X] in
theorem previous1764 (g : Erdos366.CascadeGate.Plan) :
    uniform1764 (previous g X ι) := by
  intro f
  have fst (U V : Type) [Fintype U] [Fintype V] [Nonempty V] (k : U → ℝ) :
      (𝔼 y : U × V, k y.1) = 𝔼 x : U, k x := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp
  exact (fst (X × Fresh ι g.r) (Fresh ι g.q) (fun y => f y.1)).trans
    (fst X (Fresh ι g.r) f)

theorem layout1764 {p : Erdos366.QuotientTerm.Path A B}
    {r : Design} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι} {t : Tree β δ}
    (h : Erdos366.BaseChange.Layout I S₀ H F r x t p v) : uniform1764 p.back := by
  induction h with
  | leaf => exact fun _ => rfl
  | @node X Y Z _ _ _ _ _ _ A B C x l k J m g a p q v w r s _ _ _ _ il ir =>
    have h := compose1764 il ir
    have ht := compose1764 h (previous1764 (X:=Z) (ι:=ι) g)
    exact ht

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniform1764
#print axioms Erdos366.Skeleton.Neutral.compose1764
#print axioms Erdos366.Skeleton.Neutral.previous1764
#print axioms Erdos366.Skeleton.Neutral.layout1764
