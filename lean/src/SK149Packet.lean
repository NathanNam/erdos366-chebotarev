import SK147End
import SK139Frame

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal MeasureTheory Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

def packetLoss : ℝ :=
  ∑ i : ↥d.positiveMass, R (counts d.marked i.val) * scaledMass d (.inl i)

/-- A step with zero mass vanishes at every positive frequency.
Nothing here restricts its values on the nonpositive half-line. -/
theorem nullProfile {G : Type} [Fintype G] {D : Mesh} {q : Profile G}
    (hq : D.Step q) (hz : R q = 0) (g : G) (t : ℝ) (ht : 0 < t) : q g t = 0 := by
  have ha (m : ℕ) (hm : m ≤ D.N) : 0 < D.z m :=
    D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le D.N) hm (Nat.zero_le _))
  have hzero : (∫ u in Set.Ioi (0:ℝ), (q g u:ℝ)/u^2) = 0 := by
    unfold R at hz
    exact (sum_eq_zero_iff_of_nonneg (fun j _ =>
      integral_nonneg (fun _ => by positivity))).mp hz g (mem_univ _)
  have hqae := (integral_eq_zero_iff_of_nonneg (fun u => by
    change (0:ℝ) ≤ (q g u:ℝ)/u^2
    positivity) (Mesh.intR hq g)).mp hzero
  have hcell (m : ℕ) (hm : m < D.N) : q g (D.z m) = 0 := by
    have hpos : D.z m < D.z (m+1) := D.increasing hm.le hm (Nat.lt_succ_self _)
    let I := Set.Ico (D.z m) (D.z (m+1))
    have hsub : I ⊆ Set.Ioi (0:ℝ) := fun _ hu => (ha m hm.le).trans_le hu.1
    have : (ae (volume.restrict I)).NeBot := by
      constructor
      intro he
      have hv := congrArg (fun μ : Measure ℝ => μ Set.univ) (ae_eq_bot.mp he)
      simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        I,Real.volume_Ico,Measure.coe_zero,Pi.zero_apply] at hv
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpos)).ne' hv
    have hI : ∀ᵐ u ∂volume.restrict I, (q g u:ℝ)/u^2 = 0 :=
      ae_restrict_of_ae_restrict_of_subset hsub hqae
    obtain ⟨u,hu,he⟩ := ((ae_restrict_mem measurableSet_Ico).and hI).exists
    rw [hq.on_cell g m hm u hu] at he
    have hp : 0 < u := hsub hu
    exact_mod_cast (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ hp.ne')
  by_cases hm : t ∈ Set.Ico (D.z 0) (D.z D.N)
  · suffices aux : ∀ k ≤ D.N, t < D.z k → q g t = 0 from aux D.N le_rfl hm.2
    intro k
    induction k with
    | zero => exact fun _ h => False.elim ((not_lt.mpr hm.1) h)
    | succ k ih =>
      intro hk hu
      by_cases hl : t < D.z k
      · exact ih (by omega) hl
      · rw [hq.on_cell g k hk t ⟨le_of_not_gt hl,hu⟩,hcell k hk]
  · exact hq.off_grid g t ht hm

theorem nullContact (D : Mesh) (q : Profile (Aut E))
    (h : ∀ g t, 0 < t → q g t = 0) : D.C q = 0 := by
  have hz (p : Nat.Primes) : fullContactPrime (D.z 0) D.M q p = 0 := by
    refine sum_eq_zero fun v _ => ?_
    unfold fullContactAt
    apply mul_eq_zero_of_right
    apply mul_eq_zero_of_right
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.2.pos
    have he (i : Fin D.M) (g : Aut E) : q g ((p.val:ℝ)^i.val*u) = 0 :=
      h g _ (mul_pos (pow_pos hp _) (D.positive.trans_le hu.1))
    simp [fullFn,fullTotal,he]
  simp [Mesh.C,fullContact,hz]

theorem nullValue (D : Mesh) (q : Profile (Aut E))
    (h : ∀ g t, 0 < t → q g t = 0) : D.value q = 0 := by
  have hr : R q = 0 := by
    refine sum_eq_zero fun g _ => ?_
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [h g t ht]
  have hr' : R2 q = 0 := by
    refine sum_eq_zero fun g _ => ?_
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [h g t ht]
  have hgrid (g : Aut E) (m : ℕ) (hm : m < D.N) : gridValues D.z q g m = 0 := by
    have hp := D.positive.trans_le (D.increasing.monotoneOn
      (Nat.zero_le D.N) hm.le (Nat.zero_le m))
    unfold gridValues
    exact_mod_cast h g _ hp
  have ha : D.A q = 0 := by
    unfold Mesh.A archGrid
    apply div_eq_zero_iff.mpr
    left
    refine sum_eq_zero fun φ _ => sum_eq_zero fun g _ => ?_
    rw [labelGrid_congr (c' := fun _ => 0) (d' := fun _ => 0) (hgrid g)
      (show ∀ m, m < D.N →
        (if partner φ g = g then (fun _ => 0) else gridValues D.z q (partner φ g)) m = 0
        from fun m hm => by split <;> first | rfl | exact hgrid _ m hm)]
    simp [labelGrid,gridDiag,gridCross,gridReflect,diagonalSource,crossSource,reflectionSource]
  simp [Mesh.value,hr,hr',ha,nullContact D q h]

theorem packetBridge :
    leafEnergy d + packetContacts d - packetLoss d = d.packetCosts := by
  let term (j : P) := d.mesh.C (counts d.marked j) -
    B (counts d.marked j) * R (counts d.marked j) / (Module.finrank ℚ E:ℝ) +
      ∑ l, d.mesh.value (SlotEnergy.indicator d.marked j l) / share d l
  calc
    _ = ∑ j ∈ d.positiveMass, term j := by
      rw [leafEnergy,packetContacts,packetLoss,← sum_add_distrib,← sum_sub_distrib,
        sum_subtype d.positiveMass (p := fun i => i ∈ d.positiveMass) (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro i _
      simp only [term,scaledMass,Sum.elim_inl]
      ring
    _ = ∑ j, term j := by
      refine sum_subset (subset_univ _) ?_
      intro i hi ho
      have hz : R (counts d.marked i) = 0 :=
        le_antisymm (le_of_not_gt (fun h => ho (mem_filter.mpr ⟨hi,h⟩)))
          (Component.Splice.Cross.nonneg_R _)
      have hq := nullProfile (d.step i) hz
      have hl (l : L) (g : Aut E) (t : ℝ) (ht : 0 < t) :
          SlotEnergy.indicator d.marked i l g t = 0 := by
        have he : ∑ j, SlotEnergy.indicator d.marked i j g t = 0 := hq g t ht
        exact (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp he l (mem_univ _)
      simp [term,hz,nullContact d.mesh _ hq,fun l => nullValue d.mesh _ (hl l)]
    _ = _ := rfl

end
end Erdos366.Skeleton.Neutral
