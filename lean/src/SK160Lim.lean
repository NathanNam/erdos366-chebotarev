import SK160LimLog
import SK160LimGrowth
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

variable (q : ∀ G : ℕ, Plan d G) (hg : geometry d q)
  (i : ↥d.positiveMass) (l : L)

/-- Exact normalization of one group, including the empty-list case. -/
theorem currentCharge_normalized (p : Plan d G) (a : Fin p.A) (V : Labels E L)
    (hV : (p.current i).filter (fun z => z.1 = l) = V) :
    let t := Real.sqrt (1 + rmsCap d p a i l ^ 2)
    currentCharge d p a i l / ((batch G : ℝ) * p.out.mass) =
    (p.tag l).mass / p.out.mass *
      ((∑ φ : E →+* ℂ, rawAt d p V φ) / Module.finrank ℚ E +
        (∑ z ∈ V, ((reciprocal d p z).2 - (reciprocal d p z).1)) *
        (Real.log (t ^ 2 + jointConstant * ((V.card : ℝ) - 1) * t) / 2)) := by
  simp only [currentCharge,hV]
  split
  · have hb := Erdos366.LeafScale.batch_pos G
    have normalize (s b o A r y : ℝ) (hb : 0 < b) :
        s*b*(A+r/2*y) / (b*o) = s/o*(A+r*(y/2)) := by
      rw [div_mul_eq_mul_div r 2 y, mul_div_assoc r y 2, mul_comm s b, mul_assoc b s,
        mul_div_mul_left _ _ hb.ne', div_mul_eq_mul_div]
    exact normalize _ _ _ _ _ _ hb
  · rename_i h
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [rawAt]

include hg in
omit [IsGalois ℚ E] in
theorem rmsCap_bracket (a : ∀ G, Fin (q G).A) :
    ∀ᶠ G : ℕ in atTop,
      Real.exp (feeCap d (q G) (a G) i l) ≤ rmsCap d (q G) (a G) i l ∧
      rmsCap d (q G) (a G) i l ≤ Real.exp (feeCap d (q G) (a G) i l + tiny 1 G) := by
  filter_upwards [hg.2.2 1] with G hG
  refine ⟨le_max_left _ _, max_le ?_ ?_⟩
  · exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by unfold tiny; positivity))
  · apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq,← Real.exp_add,← two_mul]
    exact (hG l).2 (a G) (.inl i)

private theorem uniformChoice {N : ℕ → ℕ} (h : ∀ G, 0 < N G)
    (P : ∀ G, Fin (N G) → Prop)
    (hp : ∀ a : ∀ G, Fin (N G), ∀ᶠ G : ℕ in atTop, P G (a G)) :
    ∀ᶠ G : ℕ in atTop, ∀ i, P G i := by
  have hex (G : ℕ) : ∃ a, P G a → ∀ i, P G i := by
    by_cases ht : ∀ i, P G i
    · exact ⟨⟨0,h G⟩,fun _ => ht⟩
    obtain ⟨i,hi⟩ := not_forall.mp ht
    exact ⟨i,fun h' => False.elim (hi h')⟩
  choose a ha using hex
  exact (hp a).mono ha

include hg in
/-- The actual mixed current group on a fixed leaf. Both the cap and
the measured square enter the bound, with uniformity over all index choices. -/
theorem currentLimit (U : Labels E L)
    (hU : ∀ᶠ G in atTop, ((q G).current i).filter (fun z => z.1=l) = U) (A R : ℝ)
    (hA : Tendsto (fun G => (∑ φ : E →+* ℂ, rawAt d (q G) U φ) / Module.finrank ℚ E)
      atTop (𝓝 A))
    (hR : ∀ k : ℕ, ∀ᶠ G in atTop, |(∑ z ∈ U, ((reciprocal d (q G) z).2 -
      (reciprocal d (q G) z).1)) - R| ≤ tiny k G) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ G in atTop, ∀ a : Fin (q G).A,
      currentCharge d (q G) a i l / ((batch G : ℝ) * (q G).out.mass) ≤
      A + R * (omega d (q G) a (.inl i) l + GainLink.fieldDisc E / 2 -
        Real.log (2 * Real.pi * Real.exp 1) / 2) + ε := by
  intro ε hε
  refine uniformChoice (N := fun G => (q G).A) (fun G => (q G).many) _ ?_
  intro a
  have hM := feeCap_growth d q hg a i l
  have hp : feeRapid (fun G => ((q G).tag l).mass / (q G).out.mass) 1 :=
    fun k => (hg.2.2 k).mono fun _ h => (h l).1
  have hL := feeLog_limit _ _ (jointConstant * ((U.card : ℝ) - 1))
    hM.1 (rmsCap_bracket d q hg i l a)
  have hW := feeCombine _ (fun G => ∑ z ∈ U,
    ((reciprocal d (q G) z).2 - (reciprocal d (q G) z).1)) _ _ _ R A hp hR hA hL hM.2
  filter_upwards [hU,hW.eventually_le_const hε] with G hG h
  rw [currentCharge_normalized d i l (q G) (a G) U hG]
  exact (sub_le_iff_le_add'.mp h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.currentCharge_normalized
#print axioms Erdos366.Skeleton.Neutral.rmsCap_bracket
#print axioms Erdos366.Skeleton.Neutral.currentLimit
