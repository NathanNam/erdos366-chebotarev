import SK155OrderBase
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

open Erdos366.DMap
variable (b : Stage d) (τ : E →ₐ[ℚ] ℂ)

theorem colRowSym (i : Fin (n+1)) :
    colRow d b τ none (.inl i) = symCoord i := by
  funext l
  simp only [colRow,symCoord,eq_comm]

theorem colRowScalar (j : S) :
    colRow d b τ none (.inr j) = scalarCoord j := by
  funext l
  simp only [colRow,scalarCoord,eq_comm]

/-- The symmetric block embeds by applying the integer flag directly over ℂ. -/
theorem colRowFlag (p : Nat.Primes) (v : PPlace E p.val) (i : Fin (n+1)) :
    colRow d b τ (some ⟨p,v⟩) (.inl i) = flagRow (b.family p v).f i := by
  funext l
  cases l with
  | inl k =>
    let θ := τ.toRingHom.comp (algebraMap (𝓞 E) E)
    let f := (b.family p v).f
    change θ (SymStep.entry n i.val k.val (f.i : 𝓞 E) f.j f.k f.l) =
      SymStep.entry n i.val k.val (f.i : ℂ) f.j f.k f.l
    rw [SymStep.entry_map]
    simp only [map_intCast]
  | inr k => simp [colRow,flag,flagRow]

theorem colRowScalarAt (f : Option (Σ p : Nat.Primes, PPlace E p.val)) (j : S) :
    colRow d b τ f (.inr j) = scalarCoord j := by
  cases f with
  | none => exact colRowScalar d b τ j
  | some pv =>
    funext l
    cases l with
    | inl k => simp [colRow,flag,scalarCoord]
    | inr k =>
      by_cases he : j = k
      · subst k
        simp [colRow,flag,scalarCoord]
      · simp [colRow,flag,scalarCoord,he,Ne.symm he]

theorem colIdDot (i : Coord n S) (w : Coord n S → ℂ) :
    (∑ l, colRow d b τ none i l * w l) = w i := by
  simp [colRow,ite_mul]

theorem colScalarDot (f : Option (Σ p : Nat.Primes, PPlace E p.val)) (i : S)
    (w : Coord n S → ℂ) :
    (∑ l, colRow d b τ f (.inr i) l * w l) = w (.inr i) := by
  rw [colRowScalarAt, ← colRowScalar d b τ i, colIdDot]

end
end Erdos366.Skeleton.Neutral
