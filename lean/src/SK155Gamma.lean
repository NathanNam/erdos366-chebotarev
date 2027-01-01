import SK155Lift
import SK155Dual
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

variable (b : Stage d) (τ : E →ₐ[ℚ] ℂ)
  (f : Option (Σ p : Nat.Primes, PPlace E p.val))

/-- The test index may be the original sum type or a reading-order enumeration.
Only the row matrix after archimedean scaling and its order enter. -/
theorem gammaResolve {J : Type} (M : Matrix J (Current d) (𝓞 E)) (R : J → J → Prop)
    (e : J ≃ Current d)
    (ha : ∀ (τ : E →ₐ[ℚ] ℂ) i c, τ (M i c : E) * (graphScale d c : ℂ) =
      fullRow d b τ f (e i) c)
    (ho : ∀ i j, R i j ↔ pureBefore d b.xOrd b.yOrd (e i) (e j))
    (j : Coord n S) :
    gamma M (graphScale d) R (e.symm (.inr j)) =
      ∑ τ : E →ₐ[ℚ] ℂ, Real.log
        (peak (rawQ d b τ) (colPrev d b τ f j) (colRow d b τ f j)) := by
  unfold gamma
  refine sum_congr rfl fun σ _ => ?_
  dsimp only
  apply congrArg Real.log
  refine (dualPeak (fun i c => σ (M i c : E) * (graphScale d c : ℂ))
    (fun i => R i (e.symm (.inr j))) (e.symm (.inr j))).trans ?_
  rw [← freePeak]
  simp_rw [ha,ho,e.apply_symm_apply]
  have eq : (fun w : Current d → ℂ =>
      ∀ i, pureBefore d b.xOrd b.yOrd (e i) (.inr j) →
        (∑ c, fullRow d b σ f (e i) c * w c) = 0) =
      (fun w : Current d → ℂ =>
      ∀ i, pureBefore d b.xOrd b.yOrd i (.inr j) →
        (∑ c, fullRow d b σ f i c * w c) = 0) := by
    funext w
    apply propext
    constructor
    · intro h i
      simpa using h (e.symm i)
    · exact fun h i => h (e i)
  rw [eq]

theorem pureScaled (i c : Current d) :
    τ (pureBasis d b.rows i c : E) * (graphScale d c : ℂ) =
      fullRow d b τ none i c := by
  cases i with
  | inl i =>
    cases c with
    | inl k =>
      by_cases h : i = k
      · subst k
        simp [pureBasis,graphScale,fullRow]
      · simp [pureBasis,graphScale,fullRow,h]
    | inr k => simp [pureBasis,graphScale,fullRow]
  | inr i =>
    cases c with
    | inl k => simp [pureBasis,graphScale,fullRow]
    | inr k =>
      by_cases h : i = k
      · subst k
        simp [pureBasis,graphScale,fullRow,colRow]
      · simp [pureBasis,graphScale,fullRow,colRow,h]

theorem localScaled (p : Nat.Primes) (v : PPlace E p.val) (i : TestIndex d) (c : Current d) :
    τ (localBasis d b p v i c : E) * (graphScale d c : ℂ) =
      fullRow d b τ (some ⟨p,v⟩) (b.readAt i) c := by
  cases h : b.readAt i with
  | inl k =>
    simp only [localBasis,Matrix.of_apply,h]
    exact pureScaled d b τ (.inl k) c
  | inr k =>
    cases c <;> simp [localBasis,h,graphScale,fullRow,colRow]

theorem gammaPure (j : Coord n S) :
    gamma (pureBasis d b.rows) (graphScale d) (pureBefore d b.xOrd b.yOrd) (.inr j) =
      ∑ τ : E →ₐ[ℚ] ℂ, Real.log
        (peak (rawQ d b τ) (colPrev d b τ none j) (colRow d b τ none j)) :=
  gammaResolve d b none _ _ (Equiv.refl _) (pureScaled d b) (fun _ _ => Iff.rfl) j

theorem gammaLocal (hb : ordered d b) (p : Nat.Primes) (v : PPlace E p.val) (j : Coord n S) :
    gamma (localBasis d b p v) (graphScale d) (· < ·) (b.readAt.symm (.inr j)) =
      ∑ τ : E →ₐ[ℚ] ℂ, Real.log
        (peak (rawQ d b τ) (colPrev d b τ (some ⟨p,v⟩) j) (colRow d b τ (some ⟨p,v⟩) j)) :=
  gammaResolve d b (some ⟨p,v⟩) _ _ b.readAt (fun σ => localScaled d b σ p v) hb.2.2 j

end
end Erdos366.Skeleton.Neutral
