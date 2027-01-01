import SK1776End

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


open Erdos366.FixedTaps WindowPrice
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice Erdos366.Nested
open Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
open Erdos366.TwoCuts
set_option maxHeartbeats 840000
set_option maxRecDepth 12000
variable {X Y ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {I : Sector} {H S₀ : ℝ} {p : Erdos366.QuotientTerm.Path A B}
    {t : Tree β δ} {F : δ → Law ι} {z : β → X → Vec ι}
    {v₁ : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
omit [IsGalois ℚ E]

omit [Fintype X] [Nonempty X] in
theorem follow1777 {W : Type} [Fintype W] [Nonempty W] {C : Env W}
    {q : Erdos366.QuotientTerm.Path B C} {a b : ℝ}
    (hp : coded1775 (E:=E) (A:=B) (fun _ _ Z => p.read Z.series) a)
    (hq : coded1775 (E:=E) (A:=C) (fun _ _ Z => q.read Z.series) b) :
    coded1775 (E:=E) (A:=C) (fun _ _ Z => (follow p q).read Z.series) (a+b) := by
  exact sum1775 (pull1775 hp q.local_map) hq

theorem tree1777 (E : Type) [Field E] [NumberField E]
    (h : Erdos366.BaseChange.Layout I S₀ H F r z t p v₁)
    (ht : Ordered I t) (hx : Inputs A z a₀ t) :
    B.Typed (rootSector t) v₁ ∧
    coded1775 (E:=E) (A:=B) (fun _ _ Z => p.read Z.series) (expense ι t H S₀) := by
  induction h with
  | leaf =>
    refine ⟨hx.1,?_⟩
    simp only [expense,nodes,Nat.cast_zero,zero_mul]
    exact bottom1775
  | @node X Y Z _ _ _ _ _ _ A B C x l k J m g a p q v w r s _ _ hg _ il ik =>
    obtain ⟨tv,pl⟩ := il ht.2.2.1 hx.1
    obtain ⟨tw,pk⟩ := ik ht.2.2.2 (inputs_pull p hx.2)
    have ty := product_typed (F m) (inside ht.2.2.1) (inside ht.2.2.2)
      (tv.comp q.local_map) tw
    refine ⟨output_type C g.mid g.drop₁ J g.drop₂ ι g.r g.q,?_⟩
    have hk : coded1775 (E:=E) (A:=env g C J ι)
        (fun _ _ Z₀ => (cutPath g C J (raw q (F m) v w) H).read Z₀.series)
        (2 * toll (Fintype.card ι) H S₀) := codePair1776 E ty hg
    rw [show expense ι (.node J m l k) H S₀ =
        expense ι l H S₀ + expense ι k H S₀ + 2 * toll (Fintype.card ι) H S₀ by
          simp only [expense,nodes,Nat.cast_add,Nat.cast_one]
          ring]
    exact follow1777 (p:=follow p q) (q:=cutPath g C J (raw q (F m) v w) H)
      (follow1777 (p:=p) (q:=q) pl pk) hk

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.follow1777
#print axioms Erdos366.Skeleton.Neutral.tree1777
