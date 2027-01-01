import SK245End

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


open WindowPrice Finset
open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 7200000


theorem sort262 {Z : Type} [Fintype Z] (f : Z → ℝ) :
    ∃ o : Z ≃ Fin (Fintype.card Z), Antitone (f ∘ o.symm) := by
  let g := Fintype.equivFin Z
  let u : Z → ℝ ×ₗ Fin (Fintype.card Z) := fun i => toLex (-f i,g i)
  have h : Function.Injective u := fun _ _ eq =>
    g.injective (congrArg Prod.snd (toLex.injective eq))
  let : PartialOrder Z := PartialOrder.lift u h
  have hf : Antitone f := by
    intro i j hij
    exact neg_le_neg_iff.mp (Prod.Lex.toLex_le_toLex'.mp
      (show u i ≤ u j from hij)).1
  obtain ⟨o,_,ho⟩ := sorted229 f hf
  exact ⟨o,ho⟩

/-- Recenter the nonnegative row prices by one common amount, retaining
the exact prescribed mean even if some resulting widths are negative. -/
theorem fit262 {C : Type} [Fintype C] [Nonempty C]
    (r : Readings E C G) (f : Fin r.A × C → ℝ) (S R : ℝ)
    (hr : (𝔼 i, f i) ≤ S/(Fintype.card C:ℝ) + R) :
    ∃ w : Fin r.A × C → ℝ, (𝔼 i, price245 r w i) = S ∧ ∀ i, f i ≤ w i + R := by
  have : Nonempty (Fin r.A) := ⟨⟨0,r.many⟩⟩
  have hp : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let q := S/(Fintype.card C:ℝ)
  let c := (𝔼 i, f i) - q
  refine ⟨fun i => f i - c,?_,?_⟩
  · simp only [price245,← mul_expect,expect_sub_distrib,Fintype.expect_const]
    rw [show (𝔼 i, f i) - c = q by unfold c;ring]
    unfold q
    field_simp
  · intro i
    unfold c q
    linarith only [hr]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sort262
#print axioms Erdos366.Skeleton.Neutral.fit262
