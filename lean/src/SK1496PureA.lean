import SK242End
import SK1493End
import SK159LogRows
import SK182Within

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


open Finset Module
open Global366.GainLink.Packet

variable (r : Matrix (Padded d) (Coord n S) (𝓞 E))
    (xo : Padded d ≃ Fin (Fintype.card (Padded d)))
    (yo : Coord n S ≃ Fin (Fintype.card (Coord n S)))

def pureOrder1496 : Current d ≃ TestIndex d :=
  (xo.sumCongr yo).trans (finSumFinEquiv.trans (finCongr Fintype.card_sum.symm))

local notation "ord" => pureOrder1496 d xo yo

omit [IsGalois ℚ E] in
theorem pureLt1496 (i j : Current d) :
    ord i < ord j ↔ pureBefore d xo yo i j := by
  cases i with
  | inl a =>
    cases j with
    | inl b => exact Iff.rfl
    | inr b =>
      change (xo a).val < Fintype.card (Padded d) + (yo b).val ↔ True
      exact iff_true_intro ((xo a).isLt.trans_le (Nat.le_add_right _ _))
  | inr a =>
    cases j with
    | inl b =>
      change Fintype.card (Padded d) + (yo a).val < (xo b).val ↔ False
      exact iff_false_intro (not_lt_of_ge ((xo b).isLt.le.trans (Nat.le_add_right _ _)))
    | inr b =>
      change Fintype.card (Padded d) + (yo a).val <
        Fintype.card (Padded d) + (yo b).val ↔ (yo a).val < (yo b).val
      omega

omit [IsGalois ℚ E] in
theorem pureLtSymm1496 (i j : TestIndex d) :
    i < j ↔ pureBefore d xo yo ((ord).symm i) ((ord).symm j) := by
  rw [← pureLt1496,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def pureMatrix1496 : Matrix (TestIndex d) (Current d) (𝓞 E) :=
  (pureBasis d r).submatrix (ord).symm id

omit [IsGalois ℚ E] in
theorem pureBijective1496 : Function.Bijective (pureMatrix1496 d r xo yo).mulVec := by
  have hp : IsUnit (pureBasis d r).det := by
    have eq : pureBasis d r = Matrix.fromBlocks 1 (-r) 0 1 := by
      ext i j
      cases i <;> cases j <;> simp [pureBasis,Matrix.one_apply]
    rw [eq,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,one_mul]
    exact isUnit_one
  have hb : Function.Bijective (pureBasis d r).mulVec := by
    have hl : Function.LeftInverse ((pureBasis d r)⁻¹).mulVec (pureBasis d r).mulVec := by
      intro z
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hp,Matrix.one_mulVec]
    have hr : Function.RightInverse ((pureBasis d r)⁻¹).mulVec (pureBasis d r).mulVec := by
      intro z
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hp,Matrix.one_mulVec]
    exact ⟨hl.injective,hr.surjective⟩
  let e : (Current d → 𝓞 E) ≃ (TestIndex d → 𝓞 E) :=
    Equiv.arrowCongr ord (Equiv.refl _)
  exact e.bijective.comp hb

omit [IsGalois ℚ E] in
theorem pureEntry1496 :
    ∀ᶠ G : ℕ in atTop, boundedEntries (pureMatrix1496 d r xo yo) (Real.exp ((G:ℝ)^2)) := by
  unfold boundedEntries
  refine eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ => ?_
  exact (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually (eventually_ge_atTop _)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pureOrder1496
#print axioms Erdos366.Skeleton.Neutral.pureLt1496
#print axioms Erdos366.Skeleton.Neutral.pureLtSymm1496
#print axioms Erdos366.Skeleton.Neutral.pureMatrix1496
#print axioms Erdos366.Skeleton.Neutral.pureBijective1496
#print axioms Erdos366.Skeleton.Neutral.pureEntry1496
