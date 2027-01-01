import SK1786End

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
set_option maxHeartbeats 1680000
set_option maxRecDepth 14000
omit [IsGalois ℚ E]
variable (sys : System E) (pr : Finset Nat.Primes) (q : ∀ G : ℕ, Plan d G)
    (u : ∀ G : ℕ, Appendix1784 d (q G))

theorem mean1789 {ε : ℝ} (g : 0 < G) (a b f : ℕ → ℝ)
    (h : |prefixMean G (fun l => a l - f l)| ≤ ε/2)
    (hc : ∀ l, |b l - a l| ≤ ε/2) :
    |prefixMean G (fun l => b l - f l)| ≤ ε := by
  have hG : 0 < (G:ℝ)^40 := by positivity
  have err : |prefixMean G (fun l => b l - a l)| ≤ ε/2 := by
    unfold prefixMean
    rw [abs_div,abs_of_pos hG]
    apply (div_le_iff₀ hG).mpr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => hc (i.val+1))).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  have eq : prefixMean G (fun l => b l - f l) =
      prefixMean G (fun l => b l - a l) + prefixMean G (fun l => a l - f l) := by
    unfold prefixMean
    rw [← add_div,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add err h).trans (by linarith))

theorem tests1789 (rows : Matrix (Padded d) (Coord n S) (𝓞 E))
    (xo : Padded d ≃ Fin (Fintype.card (Padded d)))
    (yo : Coord n S ≃ Fin (Fintype.card (Coord n S))) {cap : ℝ}
    (h : tests d rows xo yo sys pr cap (fun G => XZ d (q G)) (fun G => first d (q G)))
    (hc : ∀ k : ℕ, ∀ᶠ G : ℕ in atTop, ∃ e : ℝ,
      cheap1785 d (q G) (u G) sys.C sys.v₀ 0 e ∧
      (Fintype.card (Padded d ⊕ Coord n S):ℝ) * e / ((batch G:ℝ) * (q G).out.mass) ≤ tiny k G ∧
      (Fintype.card (Alphabet d):ℝ) * e / ((batch G:ℝ) * (q G).out.mass) ≤ tiny k G) :
    tests d rows xo yo sys pr cap (fun G => XZ d (augment1784 d (q G) (u G)))
      (fun G => first d (augment1784 d (q G) (u G))) := by
  intro ε he
  have half := half_pos he
  have small : ∀ᶠ G : ℕ in atTop, tiny 1 G ≤ ε/2 := by
    simpa only [tiny,pow_one] using
      (tendsto_one_div_atTop_nhds_zero_nat.eventually (ge_mem_nhds half))
  filter_upwards [h _ half, hc 1, small, eventually_gt_atTop 0] with G prev extra se hg
  obtain ⟨e,pay,s₁,s₂⟩ := extra
  have hx : fee (first d (augment1784 d (q G) (u G))) pr = fee (first d (q G)) pr := rfl
  have hz : fee (XZ d (augment1784 d (q G) (u G))) pr = fee (XZ d (q G)) pr := rfl
  constructor
  · intro H h₀ hH t ht mono w
    simp only [hx]
    exact mean1789 hg (fun l => increment (first d (q G)) sys pr l (pureBasis d rows) w)
      (fun l => increment (first d (augment1784 d (q G) (u G)))
      sys pr l (pureBasis d rows) w) _ (prev.1 H h₀ hH t ht mono)
      (fun l => (augmentedInc1786 d (q G) (u G) (onX d) sys pr l pay
        (pureBasis d rows) w).trans (s₁.trans se))
  · intro M hm bd w hw rng
    simp only [hz]
    exact mean1789 hg (fun l => increment (XZ d (q G)) sys pr l (mixedRows d M) w)
      (fun l => increment (XZ d (augment1784 d (q G) (u G)))
      sys pr l (mixedRows d M) w) _ (prev.2 M hm bd w hw rng)
      (fun l => (augmentedInc1786 d (q G) (u G) id sys pr l pay
        (mixedRows d M) w).trans (s₂.trans se))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mean1789
#print axioms Erdos366.Skeleton.Neutral.tests1789
