import AI21Point

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open MeasureTheory Set
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m k : ℕ}
  {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E)
  (i : Cell A false γ) (C : Table A q γ E k) (Y : Table A q γ E m)
variable [Fintype β] [NumberField E] [IsGalois ℚ E]
  (F : Coordinates p E k) (w : Fin k → ℝ)
variable [Fintype γ] (color : ℝ → γ)

/-- A common price bound covers every cell and the unique earlier table. -/
def Enough (M : ℝ) : Prop :=
  ∀ (h : Valid g q pos D C) (Y : Table A q γ E m), Paired g q pos D C Y →
    ∀ i, cellPrice g q pos D i C Y F h ≤ M

omit [Fintype γ] in
theorem enough_mono {M N : ℝ} (h : Enough g q pos D C F M) (hle : M ≤ N) :
    Enough g q pos D C F N :=
  fun a b c i => (h a b c i).trans hle

theorem enough_exists : ∃ M, Enough g q pos D C F M := by
  by_cases h : Valid g q pos D C
  · obtain ⟨W,_,hW⟩ := table_exists g q pos D C h
    obtain ⟨M,hM⟩ := (finite_range (fun i => cellPrice g q pos D i C W F h)).bddAbove
    refine ⟨M,fun _ Y hy i => ?_⟩
    rw [hW Y hy]
    exact hM (mem_range_self i)
  · exact ⟨0,fun hv => (h hv).elim⟩

variable {δ : Type} [Finite δ] (tags : δ → β → Fontaine.Branch p E)
    (tables : δ → Table A q γ E k)

/-- In particular δ may run through every embedding of the number field. -/
theorem all_prices : ∃ M, 0 ≤ M ∧ ∀ e, Enough (tags e) q pos D (tables e) F M := by
  choose b hb using fun e => enough_exists (tags e) q pos D (tables e) F
  obtain ⟨M,hM⟩ := (finite_range b).bddAbove
  exact ⟨max 0 M,le_max_left _ _,fun e => enough_mono _ _ _ _ _ _ (hb e)
    ((hM (mem_range_self e)).trans (le_max_right _ _))⟩

theorem both_prices (G : Coordinates p E k) :
    ∃ M, 0 ≤ M ∧ ∀ e, Enough (tags e) q pos D (tables e) F M ∧
      Enough (tags e) q pos D (tables e) G M := by
  obtain ⟨a,ha,ha'⟩ := all_prices q pos D F tags tables
  obtain ⟨b,_,hb'⟩ := all_prices q pos D G tags tables
  exact ⟨max a b,ha.trans (le_max_left _ _),fun e =>
    ⟨enough_mono _ _ _ _ _ _ (ha' e) (le_max_left _ _),
     enough_mono _ _ _ _ _ _ (hb' e) (le_max_right _ _)⟩⟩

end
end Erdos366.HeadBlock
