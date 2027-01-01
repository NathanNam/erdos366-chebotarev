import SK158End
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

open Erdos366.DMap
variable (p : Nat.Primes) (v : PPlace E p.val)

/-- Vanishing on the entire symmetric flag is exactly vanishing on
the corresponding coordinate block, over the complex numbers. -/
theorem flagKernel (f : Fontaine93.Flag) (z : Coord n S → ℂ) :
    (∀ i : Fin (n+1), (∑ j, flagRow f i j * z j) = 0) ↔
    ∀ i : Fin (n+1), z (.inl i) = 0 := by
  let M := SymStep.powerMatrix n (f.i : ℂ) f.j f.k f.l
  let y := fun i : Fin (n+1) => z (.inl i)
  have h (i : Fin (n+1)) : (∑ j, flagRow f i j * z j) = M.mulVec y i := by
    rw [Fintype.sum_sum_type]
    simp [flagRow,M,y,Matrix.mulVec,dotProduct,SymStep.powerMatrix]
  simp_rw [h]
  have hd : (f.i : ℂ) * f.l - f.j * f.k = 1 := by exact_mod_cast f.det
  have hu : IsUnit M.det := by
    unfold M
    rw [SymStep.powerMatrix_det, hd, one_pow]
    exact isUnit_one
  constructor
  · intro he
    have hz : M.mulVec y = 0 := funext he
    have hy := congrArg (M⁻¹).mulVec hz
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M hu,Matrix.one_mulVec,
      Matrix.mulVec_zero] at hy
    exact fun i => congrFun hy i
  · intro he
    have hz : y = 0 := funext he
    rw [hz,Matrix.mulVec_zero]
    exact fun _ => rfl

/-- A scalar row sees either the whole symmetric block or none of it.
Only the former case needs the inverse flag. -/
theorem coldScalarPrev (ho : ordered d b) (τ : E →ₐ[ℚ] ℂ) (j : S) :
    colPrev d b τ (some ⟨p,v⟩) (.inr j) =
    colPrev d b τ none (.inr j) := by
  rw [colPrevScalar d b τ ho]
  funext z
  apply propext
  constructor
  · intro h
    refine ⟨fun i hi => ?_,trivial⟩
    cases i with
    | inr l =>
      have hs := h _ (ho.1 (.inr l) (.inr j) hi)
      rwa [colScalarDot] at hs
    | inl l =>
      apply (flagKernel (b.family p v).f z).mp _ l
      intro k
      have hs := h _ (ho.1 (.inl k) (.inr j) hi)
      simpa only [colRowFlag] using hs
  · intro h i hi
    rcases colEarlier d b ho i (.inr j) hi with he | he
    · cases i with
      | inr k =>
        rw [colScalarDot]
        exact h.1 (.inr k) he
      | inl k =>
        simp only [colRowFlag]
        exact (flagKernel (b.family p v).f z).mpr (fun l => h.1 (.inl l) he) k
    · cases i with
      | inl k => simp [block] at he
      | inr k =>
        have eq : k = j := Option.some.inj he
        subst k
        exact (lt_irrefl _ hi).elim

theorem gammaScalar (ho : ordered d b) (j : S) :
    gamma (localBasis d b p v) (graphScale d) (· < ·) (b.readAt.symm (.inr (.inr j))) =
    gamma (pureBasis d b.rows) (graphScale d) (pureBefore d b.xOrd b.yOrd) (.inr (.inr j)) := by
  rw [gammaLocal d b ho, gammaPure]
  simp only [coldScalarPrev d b p v ho,colRowScalarAt]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flagKernel
#print axioms Erdos366.Skeleton.Neutral.coldScalarPrev
#print axioms Erdos366.Skeleton.Neutral.gammaScalar
