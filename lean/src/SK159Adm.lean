import SK159AdmBasis
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)
  (p : Nat.Primes) (v : PPlace E p.val)

/-- The mixed depths respect the full reading order. In different blocks
the two gap estimates pay for both shifts. In the symmetric block the
order is by decreasing exponent and the local slope is nonnegative. -/
theorem mixedProfile (ho : ordered d b) (hg : gaps d b 0 t) (hu : high d b t U)
    (hp : p ∈ b.pr) (hw : 0 ≤ (b.family p v).w) :
    Antitone (localDepth d b t U p v) ∧
      ∀ i, 0 ≤ localDepth d b t U p v i ∧ localDepth d b t U p v i ≤ U := by
  have step (h : Option S) : 0 ≤ ShortRows.delta d h :=
    div_nonneg (Component.Splice.Cross.nonneg_R _) (by positivity)
  have bounds (i : Coord n S) :
      0 ≤ t (block i) + w d b p v i ∧ t (block i) + w d b p v i ≤ U := by
    constructor
    · have hlo := (hg (block i) 0 (Or.inl rfl)).2.2 p hp v i (block i)
      linarith only [hlo, step (block i), abs_nonneg (w d b p v i),
          neg_le_abs (w d b p v i)]
    · linarith only [hu.2 (block i) p hp v i, le_abs_self (w d b p v i)]
  have yorder (i j : Coord n S) (h : b.yOrd i < b.yOrd j) :
      t (block j) + w d b p v j ≤ t (block i) + w d b p v i := by
    rcases colEarlier d b ho i j h with hlt | he
    · have hgap := (hg (block i) (t (block j)) (Or.inr ⟨block j,hlt,rfl⟩)).2.2 p hp v
      linarith only [hgap i (block i),hgap j (block i),step (block i),
        neg_le_abs (w d b p v i),le_abs_self (w d b p v j)]
    · rw [he]
      refine add_le_add le_rfl ?_
      rcases i with i|i <;> rcases j with j|j
      · have hji : j ≤ i := le_of_not_gt fun h' => (ho.2.1 i j h').not_ge h.le
        have hp1 : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_le
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub (Nat.cast_le.mpr (show j.val ≤ i.val from hji)) le_rfl)
          (mul_nonneg hw (Real.log_nonneg hp1))
      · simp [block] at he
      · simp [block] at he
      · exact le_rfl
  constructor
  · intro i j hij
    rcases hij.eq_or_lt with he | h
    · exact (congrArg (localDepth d b t U p v) he.symm).le
    have hb := (ho.2.2 i j).mp h
    unfold localDepth
    cases hi : b.readAt i <;> cases hj : b.readAt j <;> rw [hi,hj] at hb
    · exact le_rfl
    · exact (bounds _).2
    · exact False.elim hb
    · exact yorder _ _ hb
  · intro i
    unfold localDepth
    cases b.readAt i with
    | inl => exact ⟨hu.1.le,le_rfl⟩
    | inr j => exact bounds j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mixedProfile
