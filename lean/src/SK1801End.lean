import SK1789End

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


open WindowPrice
open scoped NumberField
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
omit [IsGalois ℚ E]

theorem cost1801 (sys : System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (q : ∀ G : ℕ, Plan d G) (u : ∀ G : ℕ, Appendix1784 d (q G)) {cap : ℝ}
    (h : costClause d sys p₀ pr cap (fun G => XZ d (q G)))
    (hc : ∀ k : ℕ, ∀ᶠ G : ℕ in atTop, ∃ e : ℝ,
      cheap1785 d (q G) (u G) sys.C sys.v₀ 0 e ∧
      (Fintype.card (Alphabet d):ℝ) * e / ((batch G:ℝ) * (q G).out.mass) ≤ tiny k G) :
    costClause d sys p₀ pr cap (fun G => XZ d (augment1784 d (q G) (u G))) := by
  intro ε he
  have half := half_pos he
  have small : ∀ᶠ G : ℕ in atTop, tiny 1 G ≤ ε/2 := by
    simpa only [tiny,pow_one] using
      (tendsto_one_div_atTop_nhds_zero_nat.eventually (ge_mem_nhds half))
  filter_upwards [h _ half, hc 1, small, eventually_gt_atTop 0] with G prev extra se hg
  obtain ⟨e,pay,bound⟩ := extra
  intro M hm bd w hw rng
  have same : prediction d (XZ d (augment1784 d (q G) (u G))) p₀ pr =
      prediction d (XZ d (q G)) p₀ pr := rfl
  simp only [discrepancy, same]
  exact mean1789 hg (fun l => increment (XZ d (q G)) sys pr l M w)
    (fun l => increment (XZ d (augment1784 d (q G) (u G))) sys pr l M w)
    (fun l => prediction d (XZ d (q G)) p₀ pr l M w) (prev M hm bd w hw rng)
    (fun l => (augmentedInc1786 d (q G) (u G) id sys pr l pay M w).trans (bound.trans se))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cost1801
