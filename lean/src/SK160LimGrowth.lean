import SK159End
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

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

/-- Polynomial control of the old log lengths for one leaf and one index.
The exponent may depend on the geometric calibration. -/
theorem feeLength (p : Plan d G) (a : Fin p.A) (l : L) {C : ℝ} {k : ℕ}
    (hC : 0 < C) (ho : oldBands d p C k) (hG : 1 ≤ (G:ℝ)) :
    let u := ∑ z ∈ p.old a, if z.1 = l then logSize z.2.2 else 0
    0 ≤ u ∧ u ≤ C^2 * (G:ℝ)^(k+1) := by
  have h : ((p.old a).card : ℝ) ≤ C * G := by
    refine le_trans ?_ ho.1
    exact Nat.cast_le.mpr (card_le_card fun z hz => mem_biUnion.mpr ⟨a,mem_univ _,hz⟩)
  constructor
  · refine sum_nonneg fun z hz => ?_
    exact ite_nonneg ((by positivity : 0 ≤ 1/C).trans (ho.2 a z hz).2.1) le_rfl
  · calc
      _ ≤ ∑ _z ∈ p.old a, C * (G:ℝ)^k := by
        refine sum_le_sum fun z hz => ?_
        split
        · exact (ho.2 a z hz).2.2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.log_nonneg hG) (Real.log_le_self (by positivity)) _) hC.le)
        · positivity
      _ = ((p.old a).card : ℝ) * (C * (G:ℝ)^k) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ C * G * (C * (G:ℝ)^k) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = C^2 * (G:ℝ)^(k+1) := by rw [pow_succ]; ring

/-- A positive multiple of the width dominates all constants. The bound
on old lengths controls the possible excess, uniformly in the batch index. -/
theorem feeGrowth {m : ℕ → ℝ} {c C x : ℝ} {k : ℕ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ᶠ G : ℕ in atTop,
      c * (G:ℝ)^100 / 2 + x ≤ m G ∧ m G ≤ 2*c * (G:ℝ)^100 + C*(G:ℝ)^k + x) :
    Tendsto m atTop atTop ∧
      ∃ (D : ℝ) (j : ℕ), ∀ᶠ G : ℕ in atTop, |m G| ≤ D * (G:ℝ)^j := by
  have ht : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have hp : Tendsto (fun G : ℕ => c * (G:ℝ)^100) atTop atTop :=
      Tendsto.const_mul_atTop hc
        ((tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [h,hp.eventually (eventually_ge_atTop (2*(b-x)))] with G hG h₁
    linarith only [h₁,hG.1]
  refine ⟨ht, 2*c+C+|x|, max 100 k, ?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop 0),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 1)]
    with G hG hm h1
  rw [abs_of_nonneg hm,add_mul,add_mul]
  exact hG.2.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC))
    ((le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h1))))

/-- The model's nominal logarithmic cap, with both constant terms. -/
def feeCap (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L) : ℝ :=
  omega d p a (.inl i) l + GainLink.fieldDisc E / 2 -
    Real.log (2 * Real.pi * Real.exp 1) / 2

theorem feeCap_growth (q : ∀ G : ℕ, Plan d G) (hg : geometry d q)
    (a : ∀ G, Fin (q G).A) (i : ↥d.positiveMass) (l : L) :
    Tendsto (fun G => feeCap d (q G) (a G) i l) atTop atTop ∧
      ∃ (D : ℝ) (j : ℕ), ∀ᶠ G : ℕ in atTop, |feeCap d (q G) (a G) i l| ≤ D * (G:ℝ)^j := by
  have hs : 0 < share d l := by unfold share; positivity
  have he : 0 < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  obtain ⟨C,k,hC,hold⟩ := hg.1
  refine feeGrowth (x := B (SlotEnergy.indicator d.marked i.val l) / Module.finrank ℚ E +
      GainLink.fieldDisc E / 2 - Real.log (2 * Real.pi * Real.exp 1) / 2)
    (k := k+1) hs (show 0 ≤ C^2 / (Module.finrank ℚ E : ℝ) by positivity) ?_
  filter_upwards [hold,hg.2.1 (1/2) (by norm_num),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 1)]
    with G hG hw h1
  have ht := abs_le.mp (hw (a G))
  have hp : 0 < (G:ℝ)^100 := pow_pos (zero_lt_one.trans_le h1) _
  have hlo := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hp).mp (show 1/2 ≤ (q G).width (a G) / (G:ℝ)^100 by linarith only [ht.1])) hs.le
  have hhi := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hp).mp (show (q G).width (a G) / (G:ℝ)^100 ≤ 2 by linarith only [ht.2])) hs.le
  have hL := feeLength d (q G) (a G) l hC hG.2.1 h1
  have hm := div_le_div_of_nonneg_right hL.2 he.le
  have hn := div_nonneg hL.1 he.le
  simp only [feeCap,omega,Sum.elim_inl,add_div]
  constructor
  · linarith only [hlo,hn]
  · rw [div_mul_eq_mul_div (C^2)]
    linarith only [hhi,hm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feeLength
#print axioms Erdos366.Skeleton.Neutral.feeGrowth
#print axioms Erdos366.Skeleton.Neutral.feeCap
#print axioms Erdos366.Skeleton.Neutral.feeCap_growth
