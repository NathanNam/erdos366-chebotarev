import SK160OldCharge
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


/-- Sum the per-marker bound at one scale. The exact normalization
cancels the varying count of packets, batch size and output mass. -/
theorem feeOld_bound (p : Plan d G) {C : ℝ} {k : ℕ} (hC : 0 < C)
    (hG : 1 ≤ (G:ℝ)) (hb : oldBands d p C k) (ht : heights d p C)
    (hm : ∀ l, (p.tag l).mass ≤ 2 * p.out.mass) :
    (∑ a, ∑ c : Current d, ∑ b, ∑ z ∈ p.old a, oldCharge d p a c b z) /
      normalizer (first d p) ≤
      (Fintype.card (Current d) * C * oldRate E C) *
        ((G:ℝ)^101 * Real.exp (-(G:ℝ))) := by
  let D := p.out.mass * oldRate E C * ((G:ℝ)^100 * Real.exp (-(G:ℝ)))
  have hmass := p.out.mass_pos
  have hD : 0 ≤ D := by unfold D oldRate oldPsiBound; positivity
  have hi (a : Fin p.A) (c : Current d) (b : Fin (batch G)) :
      (∑ z ∈ p.old a, oldCharge d p a c b z) ≤ C * G * D := by
    have hsub : p.old a ⊆ univ.biUnion p.old := fun z hz =>
      mem_biUnion.mpr ⟨a,mem_univ _,hz⟩
    have hc : ((p.old a).card : ℝ) ≤ C * G :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans hb.1
    calc
      _ ≤ ∑ _ ∈ p.old a, D := sum_le_sum fun z hz =>
        oldCharge_le d p hC hG ht a c b z (hb.2 a z hz).1 (hb.2 a z hz).2.1 (hm z.1)
      _ = ((p.old a).card : ℝ) * D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hD
  have hn : 0 < normalizer (first d p) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr p.many) (Erdos366.LeafScale.batch_pos G)) hmass
  rw [div_le_iff₀ hn]
  calc
    _ ≤ ∑ _ : Fin p.A, ∑ _ : Current d, ∑ _ : Fin (batch G), C * G * D :=
      sum_le_sum fun a _ => sum_le_sum fun c _ => sum_le_sum fun b _ => hi a c b
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [show normalizer (first d p) = (p.A:ℝ) * batch G * p.out.mass from rfl]
      unfold D
      ring

/-- Spectral 13022–13028. Only the geometric clauses are needed to
discard all old markers in the normalized upper bound. -/
theorem feeOld (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    smallLE (fun G => (∑ a, ∑ c : Current d, ∑ b, ∑ z ∈ (q G).old a,
      oldCharge d (q G) a c b z) / normalizer (first d (q G))) (fun _ => 0) := by
  obtain ⟨C,k,hC,hplan⟩ := hg.1
  have hlim : Tendsto (fun G : ℕ => (Fintype.card (Current d) * C * oldRate E C) *
      ((G:ℝ)^101 * Real.exp (-(G:ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 101).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
          (Fintype.card (Current d) * C * oldRate E C)
  intro ε hε
  filter_upwards [hplan,hg.2.2 0,eventually_ge_atTop 1,
    hlim.eventually (ge_mem_nhds hε)] with G hG hm h1 he
  rw [zero_add]
  refine (feeOld_bound d (q G) hC (by exact_mod_cast h1) hG.2.1 hG.2.2.2.1 ?_).trans he
  intro l
  have hle : ((q G).tag l).mass / (q G).out.mass - 1 ≤ 1 := by
    simpa [tiny] using (le_abs_self _).trans (hm l).1
  apply (div_le_iff₀ (q G).out.mass_pos).mp
  linarith only [hle]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feeOld_bound
#print axioms Erdos366.Skeleton.Neutral.feeOld
