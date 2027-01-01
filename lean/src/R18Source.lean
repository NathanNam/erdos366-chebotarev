import R18Uniform
import R18Band

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 OAI.NumberTheory.Beal.Jets NumberField MeasureTheory
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {k : ℕ}
variable {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (L : J → Stack p E k) (l h : ℝ) (hl : 0 < l) (f : ℝ → J) (hf : Measurable f)

def joint (t : ℕ → ℝ) (j : J) := localValue (L j).full ((L j).shifts t)
def leading (j : J) (i : ℕ) := localValue ((L j).part i).block ((L j).part i).w
def orders (j : J) (i : ℕ) := weight ((L j).part i).block

include hl hf

theorem integrable (t : ℕ → ℝ) :
    IntegrableOn (fun u => joint L t (f u) u / u^2) (Set.Ico l h) ∧
    (∀ i, IntegrableOn (fun u => leading L (f u) i u / u^2) (Set.Ico l h)) ∧
    (∀ i, IntegrableOn (fun u => orders L (f u) i / u) (Set.Ico l h)) :=
  band_all l h hl f hf (joint L t) (leading L) (orders L)
    (fun _ => local_continuous ..) (fun _ _ => local_continuous ..)

/-- Section 6, 7881–7910, with finite aligned lists as input.
Any number of successive blocks is allowed. A single gap bound works
throughout the band. The final order integral is on the aligned band. -/
theorem separation (hb : ∀ j, Built (L j)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℕ → ℝ, Gaps k M t →
      (∫ u in Set.Ico l h, joint L t (f u) u / u^2) =
        ∑ i ∈ Finset.range k, ((∫ u in Set.Ico l h, leading L (f u) i u / u^2) +
          t i * (∫ u in Set.Ico l h, orders L (f u) i / u)) := by
  choose bound H using fun j => uniform (hb j) hl
  obtain ⟨M,hM⟩ := (Set.finite_range bound).bddAbove
  refine ⟨max 0 M, le_max_left _ _,fun t ht => ?_⟩
  apply band l h hl f hf (joint L t) (leading L) (orders L) t
    (fun _ => local_continuous ..) (fun _ _ => local_continuous ..)
  intro j u hu
  have hg : Gaps k (bound j) t :=
    larger_gap ht ((hM (Set.mem_range_self j)).trans (le_max_right _ _))
  exact ((H j).2.2 t hg).2 u hu

end
end Erdos366.Split
