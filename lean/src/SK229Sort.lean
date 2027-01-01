import SK228Taps
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort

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


/-- Put higher values first. At equal values use a linear extension of
the original partial order, so every strict comparison is preserved. -/
theorem sorted229 {Z : Type} [Fintype Z] [PartialOrder Z] (u : Z → ℝ) (hu : Antitone u) :
    ∃ ord : Z ≃ Fin (Fintype.card Z), StrictMono ord ∧ Antitone (u ∘ ord.symm) := by
  let key : Z → ℝ ×ₗ LinearExtension Z := fun z => toLex (-u z, toLinearExtension z)
  have hi : Function.Injective key := by
    intro x y h
    exact congrArg Prod.snd (toLex.injective h)
  let e : Z ≃ Set.range key := Equiv.ofInjective key hi
  let := Fintype.ofEquiv Z e
  let rank := (Fintype.orderIsoFinOfCardEq (Set.range key) (Fintype.card_congr e.symm)).symm
  let ord := e.trans rank.toEquiv
  have cmp (x y : Z) : ord x ≤ ord y ↔ key x ≤ key y := by
    change rank (e x) ≤ rank (e y) ↔ e x ≤ e y
    exact rank.le_iff_le
  refine ⟨ord, ?_, ?_⟩
  · intro x y h
    refine lt_of_le_of_ne ((cmp x y).mpr ?_) (ord.injective.ne h.ne)
    exact Prod.Lex.toLex_le_toLex'.mpr
      ⟨neg_le_neg (hu h.le), fun _ => toLinearExtension.monotone h.le⟩
  · intro i j h
    have hk := (cmp (ord.symm i) (ord.symm j)).mp (by simpa only [Equiv.apply_symm_apply])
    exact neg_le_neg_iff.mp (Prod.Lex.toLex_le_toLex'.mp hk).1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sorted229
