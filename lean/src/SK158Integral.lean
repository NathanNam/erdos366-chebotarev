import SK157End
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
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

/-- Each output block has an order profile on the original mesh.
A positive order off the mesh would force an active input at level one. -/
theorem blockOrderStep (h : Option S) :
    d.mesh.Step (fun g u => ∑ i, ShortRows.orders d h g u i) := by
  refine ⟨d.mesh.positive,d.mesh.increasing,?_,?_⟩
  · intro g m hm u hu
    exact Finset.sum_congr rfl fun i _ => congrFun
      (Component.orders_steps d.mesh d.rows d.step d.scalarStep g m hm u hu)
      (ShortRows.column n h i)
  · intro g u hu hz
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra hn
    have hi : 1 ≤ finalOrders d.scalar n g u (ShortRows.column n h i) :=
      Nat.pos_of_ne_zero hn
    let j := (d.rows.basis g u hu 1 Nat.one_pos).reindex ⟨ShortRows.column n h i,hi⟩
    exact Nat.not_succ_le_zero _ (j.property.trans (le_of_eq ((d.step j.val).off_grid g u hu hz)))

/-- The logarithmic measure of a positive half-open cell is the logarithm
of the endpoint ratio. The midpoint samples the same value as the left edge. -/
theorem logMass_mid {I : Type} [Fintype I] {D : Mesh} {q : Profile I} (hq : D.Step q) :
    B q = ∑ g, ∑ m : Fin D.N,
      (q g ((D.z m.val + D.z (m.val + 1))/2) : ℝ) *
        Real.log (D.z (m.val+1) / D.z m.val) := by
  unfold B
  refine Finset.sum_congr rfl fun g _ => ?_
  let F := fun u : ℝ => (q g u : ℝ) / u
  have ha (m : ℕ) (hm : m ≤ D.N) : D.z 0 ≤ D.z m :=
    D.increasing.monotoneOn (Nat.zero_le _) hm (Nat.zero_le _)
  have hlt (m : ℕ) (hm : m < D.N) : D.z m < D.z (m+1) :=
    D.increasing (show m ≤ D.N from hm.le) (show m+1 ≤ D.N from hm) (Nat.lt_succ_self m)
  have hi (m : ℕ) (hm : m < D.N) : IntervalIntegrable F volume (D.z m) (D.z (m+1)) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le (hlt m hm).le).mpr
      ((Mesh.intB hq g).mono_set (fun _ ht => (D.positive.trans_le (ha m hm.le)).trans_le ht.1))
  have he : (∫ u in Set.Ioi (0:ℝ), F u) = ∫ u in Set.Ico (D.z 0) (D.z D.N), F u := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun _ ht => D.positive.trans_le ht.1
    · intro u hu
      simp [F,hq.off_grid g u hu.1 hu.2]
  change (∫ u in Set.Ioi (0:ℝ), F u) = _
  rw [he, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (ha D.N le_rfl),
    ← intervalIntegral.sum_integral_adjacent_intervals hi, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := hlt m.val m.isLt
  have hp := D.positive.trans_le (ha m.val m.isLt.le)
  have hmid : (D.z m.val + D.z (m.val+1))/2 ∈ Set.Ico (D.z m.val) (D.z (m.val+1)) :=
    ⟨by linarith,by linarith⟩
  have eq : Set.EqOn F (fun t => (q g (D.z m.val) : ℝ) * t⁻¹)
      (Set.Ico (D.z m.val) (D.z (m.val+1))) := by
    intro t ht
    simp only [F, hq.on_cell g m.val m.isLt t ht, div_eq_mul_inv]
  rw [hq.on_cell g m.val m.isLt _ hmid, intervalIntegral.integral_of_le h.le,
    ← integral_Ico_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Ico eq,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_const_mul,integral_inv_of_pos hp (hp.trans h)]

theorem graphB_mid (h : Option S) :
    graphB d h = ∑ g : Gal(E/ℚ), ∑ m : Fin d.mesh.N,
      ((∑ i, ShortRows.orders d h g ((d.mesh.z m.val + d.mesh.z (m.val+1))/2) i : ℕ) : ℝ) *
        Real.log (d.mesh.z (m.val+1)/d.mesh.z m.val) :=
  logMass_mid (blockOrderStep d h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blockOrderStep
#print axioms Erdos366.Skeleton.Neutral.logMass_mid
#print axioms Erdos366.Skeleton.Neutral.graphB_mid
