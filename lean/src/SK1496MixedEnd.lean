import SK1496MixedB
import SK1496MixedPivot
import SK1496MixedActual
import SK1496MixedRate
import SK1496GammaEnd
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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.GainLink.Packet
open scoped BigOperators

variable (r : TestIndex d ⊕ Current d ≃ Fin (Count d))
  (M : Matrix (TestIndex d) (Current d) (𝓞 E))

variable (s : Readings E (Alphabet d) G) (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (h : TestIndex d → ℝ) {cap : ℝ}

omit [IsGalois ℚ E] in
theorem forecastMix1496 (hr : StrictMono (fun i => r (.inl i)))
    (hl : ∀ i j, r (.inl i) < r (.inr j)) (hm : Function.Bijective M.mulVec)
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ cap) (l : ℕ) :
    let k := Sum.elim h (fun _ : Current d => (0:ℝ)) ∘ r.symm
    |prediction d s p₀ pr l (allMix1496 d r M) k -
      testForecast d M (· < ·) (fee s pr l) h| ≤ chargeMix1496 d p₀ cap G := by
  intro k
  let b := (Module.finrank ℚ E : ℝ) * Real.log (1 + Real.exp (-reserveDepth d p₀ G))
  have hb : 0 ≤ b := mul_nonneg (by positivity)
    (Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))
  dsimp only [prediction,testForecast]
  rw [← r.sum_comp,Fintype.sum_sum_type]
  simp only [k,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    zero_mul,Finset.sum_const_zero,add_zero,noDeductMix1496 d r M hl hm,sub_zero]
  have he : chargeMix1496 d p₀ cap G = ∑ _i : TestIndex d, cap * b := by
    simp only [chargeMix1496, b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [←Finset.sum_sub_distrib,he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [←mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_nonneg (hh i).1,
    reindexGammaMix1496 d r M hr hl]
  exact (mul_le_mul_of_nonneg_left (gammaMix1496 d M (reserveDepth d p₀ G) i)
    (hh i).1).trans (mul_le_mul_of_nonneg_right (hh i).2 hb)

omit [IsGalois ℚ E] in
theorem compareMix1496 (hr : StrictMono (fun i => r (.inl i)))
    (hl : ∀ i j, r (.inl i) < r (.inr j)) (hm : Function.Bijective M.mulVec)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ cap) (hg : 0 < G) :
    let k := Sum.elim h (fun _ : Current d => (0:ℝ)) ∘ r.symm
    |prefixMean G (fun l => increment s sys pr l (mixedRows d M) h -
        testForecast d M (· < ·) (fee s pr l) h)| ≤
      |discrepancy d s sys p₀ pr (allMix1496 d r M) k| + chargeMix1496 d p₀ cap G := by
  intro k
  let f := fun l => increment s sys pr l (allMix1496 d r M) k -
    prediction d s p₀ pr l (allMix1496 d r M) k
  let e := fun l => prediction d s p₀ pr l (allMix1496 d r M) k -
    testForecast d M (· < ·) (fee s pr l) h
  have eq : (fun l => increment s sys pr l (mixedRows d M) h -
      testForecast d M (· < ·) (fee s pr l) h) = fun l => f l + e l := by
    funext l
    dsimp only [f,e]
    rw [sub_add_sub_cancel, ←actualMix1496 d r M s sys pr l h]
  rw [eq,levelMeanAdd187 G f e]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (levelMeanAbs187 hg e fun j =>
    forecastMix1496 d r M s p₀ pr h hr hl hm hh (j.val+1)))


omit [IsGalois ℚ E] in
theorem mixed1496 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (cap : ℝ) (q : ∀ g, Plan d g)
    (hp : splitSequence E pr p₀) (hc : 0 ≤ cap)
    (hfull : costClause d sys p₀ pr cap (fun g => XZ d (q g))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ M : Matrix (TestIndex d) (Current d) (𝓞 E),
      Function.Bijective M.mulVec → boundedEntries M g →
      ∀ h : TestIndex d → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
      |prefixMean g (fun l =>
        increment (XZ d (q g)) sys pr l (mixedRows d M) h -
          testForecast d M (· < ·) (fee (XZ d (q g)) pr l) h)| ≤ ε := by
  obtain ⟨u,hr,hl⟩ := order242 (joinMix1496 d)
  filter_upwards [eventually_gt_atTop 0,hfull (ε/2) (half_pos hε),
    (rateMix1496 d hp cap).eventually (gt_mem_nhds (half_pos hε))] with g hg he hsmall
  intro M hm hb h ha hh
  have big : (g:ℝ) ≤ Real.exp ((g:ℝ)^2) :=
    le_trans (by nlinarith [sq_nonneg ((g:ℝ)-1)]) (Real.add_one_le_exp _)
  have hm' := entriesMix1496 d u M (Real.one_le_exp (sq_nonneg (g:ℝ)))
    (fun i c σ => (hb i c σ).trans big)
  obtain ⟨ha',hb'⟩ := depths242 u hr hl hc h ha hh
  refine (compareMix1496 d u M (XZ d (q g)) sys p₀ pr h hr hl hm hh hg).trans ?_
  exact (add_le_add (he _ (bijMix1496 d u M hm) hm' _ ha' hb') hsmall.le).trans_eq
    (add_halves ε)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.forecastMix1496
#print axioms Erdos366.Skeleton.Neutral.compareMix1496
#print axioms Erdos366.Skeleton.Neutral.mixed1496
