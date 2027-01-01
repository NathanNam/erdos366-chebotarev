import AK21Cells

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Set MeasureTheory OAI.NumberTheory.Beal.Profile Erdos366.Sep
variable {β γ : Type} {A : Family p β} (q : β → ℕ)
variable (P : Plan k m) (φ : S →+* (prism p).R E)
  (X : Bases S P) (g : β → Fontaine.Branch p E) (r : Allocation A q γ) (V : Table A q γ E m)
  [Fintype β] [NumberField E] [IsGalois ℚ E] (i : Cell A false γ)
local notation "τ₀" => location g q i
local notation "q₀" => countAt q i

variable [Fintype γ]

theorem bound_each : ∃ M : ℝ, ∀ t, Gaps k M t → Fits q P φ X g r V t := by
  have oneCell (i : Cell A false γ) :
      ∃ M : ℝ, ∀ t, Gaps k M t → Triangular P (location g q i) (r i) (V i) →
        ∀ u : ℝ, 1 ≤ u → leading g q i V (frame P φ X) (shifted P t) u =
          sumCost P φ X (location g q i) (countAt q i) (r i) (V i) t u := by
    by_cases h : Triangular P (location g q i) (r i) (V i)
    · obtain ⟨M,_,hm⟩ := point_many P φ X _ (countAt q i) _ _ h
      exact ⟨M,fun t ht _ => hm t ht⟩
    · exact ⟨0,fun _ _ z => (h z).elim⟩
  choose b hb using oneCell
  obtain ⟨M,hM⟩ := (finite_range b).bddAbove
  exact ⟨M,fun t ht j => hb j t (larger_gap ht (hM (mem_range_self j)))⟩

variable {δ : Type} [Finite δ] (tags : δ → β → Fontaine.Branch p E)
  (R : δ → Allocation A q γ) (T : δ → Table A q γ E m)

theorem bound_all :
    ∃ M : ℝ, ∀ t, Gaps k M t → ∀ e, Fits q P φ X (tags e) (R e) (T e) t := by
  choose b hb using fun e => bound_each q P φ X (tags e) (R e) (T e)
  obtain ⟨M,hM⟩ := (finite_range b).bddAbove
  exact ⟨M,fun t ht e => hb e t (larger_gap ht (hM (mem_range_self e)))⟩

theorem joint_many {S' : Type} [CommRing S'] (φ' : S' →+* (prism p).R E) (Y : Bases S' P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, Gaps k M t → ∀ e,
      Fits q P φ X (tags e) (R e) (T e) t ∧ Fits q P φ' Y (tags e) (R e) (T e) t := by
  obtain ⟨x,hx⟩ := bound_all q P φ X tags R T
  obtain ⟨y,hy⟩ := bound_all q P φ' Y tags R T
  refine ⟨max 0 (max x y),le_max_left _ _,fun t ht e => ?_⟩
  exact ⟨hx t (larger_gap ht ((le_max_left _ _).trans (le_max_right _ _))) e,
    hy t (larger_gap ht ((le_max_right _ _).trans (le_max_right _ _))) e⟩

end
end Erdos366.ManyBlocks

