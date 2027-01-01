import M4Both
import M4Sum

namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A B D : Type} [Field K] {v : AbsoluteValue K ℝ}

variable [Fintype D] [AddCommGroup D]

/-- Prices 3.4. All prices are real, including those for arbitrary
functions of the pair. The increment compares against the price of
the same untapped tensor product in each of the two inequalities. -/
theorem mixing_cuts (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {C : Cuts A} {E : Cuts B} (hc : C.Mass) (he : E.Mass)
    {F : D → A → K} {G : D → B → K}
    (hF : C.Decay v (total F)) (hG : E.Decay v (total G))
    (hnF : total F ≠ 0) (hnG : total G ≠ 0)
    (htF : HasTap C F) (htG : HasTap E G) (b : Plane) :
    ∃ (r : ℝ) (p : (D → D → D) → ℝ),
      ↑r = ordinary P (C.prod E) (tmul (total F) (total G)) ∧
      (∀ h, ↑(p h) = tapPrice P C E F G b h) ∧
      p (fun x _ => x) - r ≤ p (· + ·) - r ∧
      p (fun _ y => y) - r ≤ p (· + ·) - r := by
  obtain ⟨a,f,hf,hfx⟩ := htF
  obtain ⟨d,g,hg,hgy⟩ := htG
  have hn := prod_ne hnF hnG
  obtain ⟨r,hr⟩ := finite_of_nonzero hv P (hc.prod he) (hF.mul hG) hn
  let p := fun h => (tapPrice P C E F G b h).unbotD 0
  have eq (h) : ↑(p h) =
      tapValue P (C.prod E) (tmul (total F) (total G)) (fun z => h (f z.1) (g z.2)) b := by
    dsimp only [p]
    rw [tapPrice_eq P C E hfx hgy]
    exact tapValue_real hv P (hc.prod he) (hF.mul hG) hn _ b
  refine ⟨r,p,hr,fun h => (eq h).trans (tapPrice_eq P C E hfx hgy b h).symm,?_,?_⟩
  · rw [sub_le_sub_iff_right, ← WithBot.coe_le_coe, eq, eq]
    exact (mixed_cost hv P hc he hF hG hf hg b).1
  · rw [sub_le_sub_iff_right, ← WithBot.coe_le_coe, eq, eq]
    exact (mixed_cost hv P hc he hF hG hf hg b).2

/-- Prices, lines 1846–1853, for arbitrary formats including countable
legs. No assumption that each individual term of either sum is nonzero. -/
theorem lemma_3_4 (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {X Y : Format} {F : D → X.Index → K} {G : D → Y.Index → K}
    (hF : ∀ x, X.cut.Decay v (F x)) (hG : ∀ y, Y.cut.Decay v (G y))
    (hnF : total F ≠ 0) (hnG : total G ≠ 0)
    (htF : HasTap X.cut F) (htG : HasTap Y.cut G) (b : Plane) :
    ∃ (r : ℝ) (p : (D → D → D) → ℝ),
      ↑r = ordinary P (X.cut.prod Y.cut) (tmul (total F) (total G)) ∧
      (∀ h, ↑(p h) = tapPrice P X.cut Y.cut F G b h) ∧
      p (fun x _ => x) - r ≤ p (· + ·) - r ∧
      p (fun _ y => y) - r ≤ p (· + ·) - r :=
  mixing_cuts hv P X.mass Y.mass (Cuts.Decay.sums hv hF) (Cuts.Decay.sums hv hG)
    hnF hnG htF htG b

end
end Erdos366.Prices.Mixing
