import SK187Level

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

universe u
/-- The two raw quantity functions are kept separate. K is the size
of the full alphabet, even if the reading uses only a subalphabet. -/
theorem upperAt187 {D : Level187.{u} G} {s : Choice187 D} {e K : ℝ}
    (hs : Gap187 D s e) (hK : 0 ≤ K) (j : Fin (G^2)) (t : D.T (s.1.val+1))
    (ht : D.step s.1 s.2 j t)
    (f F : D.T (s.1.val+1) → ℕ → ℝ)
    (hδ : ∀ a l, D.δ (s.1.val+1) a l = f a l - F a l)
    (I W : ℕ → ℝ)
    (hi : ∀ l : Fin (G^40), I (l.val+1) =
      K * (f t (l.val+1) - f (D.base s.1 s.2 j) (l.val+1)))
    (hw : ∀ l : Fin (G^40), W (l.val+1) =
      K * (F t (l.val+1) - F (D.base s.1 s.2 j) (l.val+1))) :
    prefixMean G (fun l => I l - W l) ≤ K * e := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (levelDifference187 hs j t ht) hK)
  simp only [prefixMean, ← mul_div_assoc, Finset.mul_sum]
  apply le_of_eq
  apply congrArg (fun z : ℝ => z / ((G : ℝ)^40))
  apply Finset.sum_congr rfl
  intro i _
  rw [hi i,hw i,hδ,hδ]
  ring

/-- Uniform version of the comparison for arbitrary test sets. A
single level works for every test for which the two pointwise identities
hold, even if that test is chosen after the level. -/
theorem allUpper187 (D : ∀ G : ℕ, Level187.{u} G) {A b : ℕ → ℝ}
    (hA : ∀ᶠ G in atTop, Bound187 (D G) (A G))
    (hb : ∀ᶠ G in atTop, Basal187 (D G) (b G))
    (hA0 : Tendsto (fun G => A G / (G:ℝ)) atTop (𝓝 0))
    (hb0 : Tendsto b atTop (𝓝 0)) {K : ℝ} (hK : 0 < K) :
    ∃ s : ∀ G : ℕ, 0 < G → Choice187 (D G),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ G in atTop, ∀ hg : 0 < G,
        let a := s G hg
        ∀ (j : Fin (G^2)) (t : (D G).T (a.1.val+1)),
        (D G).step a.1 a.2 j t →
        ∀ f F : (D G).T (a.1.val+1) → ℕ → ℝ,
        (∀ v l, (D G).δ (a.1.val+1) v l = f v l - F v l) →
        ∀ I W : ℕ → ℝ,
        (∀ l : Fin (G^40), I (l.val+1) =
          K * (f t (l.val+1) - f ((D G).base a.1 a.2 j) (l.val+1))) →
        (∀ l : Fin (G^40), W (l.val+1) =
          K * (F t (l.val+1) - F ((D G).base a.1 a.2 j) (l.val+1))) →
        prefixMean G (fun l => I l - W l) ≤ ε := by
  obtain ⟨s,hs⟩ := levels187 D hA hb hA0 hb0
  refine ⟨s,fun ε hε => ?_⟩
  filter_upwards [hs _ (div_pos hε hK)] with G h hg
  dsimp only
  intro j t ht f F hδ I W hi hw
  exact (upperAt187 (h hg) hK.le j t ht f F hδ I W hi hw).trans_eq
    (mul_div_cancel₀ ε hK.ne')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upperAt187
#print axioms Erdos366.Skeleton.Neutral.allUpper187
