import SK1557End
import SK1547Actual
import SK160MeshR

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


open Global366.GainLink.Packet Global366.GainLink MeasureTheory Finset
open scoped BigOperators NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem massGrid1575 {D : Mesh} {U : Type} {q : Profile U} (h : D.Step q) (g : U) :
    (∫ t in Set.Ioi (0:ℝ), (q g t:ℝ)/t) =
      ∑ m ∈ range D.N, (q g (D.z m):ℝ) * (Real.log (D.z (m+1)) - Real.log (D.z m)) := by
  let f := fun t => (q g t:ℝ) / t
  have h0 : (0:ℕ) ∈ Set.Iic D.N := Nat.zero_le _
  have hm (m : ℕ) (hw : m < D.N) : D.z m < D.z (m+1) :=
    h.increasing (show m ≤ D.N from hw.le) (show m+1 ≤ D.N from hw) (Nat.lt_succ_self m)
  have ha (m : ℕ) (hw : m < D.N) : 0 < D.z m :=
    h.positive.trans_le (h.increasing.monotoneOn h0 hw.le (Nat.zero_le m))
  have hi (m : ℕ) (hw : m < D.N) : IntervalIntegrable f volume (D.z m) (D.z (m+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (hm m hw).le]
    exact (Mesh.intB h g).mono_set fun _ ht => (ha m hw).trans_le ht.1
  have he : (∫ t in Set.Ioi (0:ℝ), f t) = ∫ t in Set.Ico (D.z 0) (D.z D.N), f t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun _ ht => h.positive.trans_le ht.1
    intro t ht
    simp [f, h.off_grid g t ht.1 ht.2]
  have hz := h.increasing.monotoneOn h0 (Set.mem_Iic.mpr le_rfl) (Nat.zero_le D.N)
  change (∫ t in Set.Ioi (0:ℝ), f t) = _
  rw [he, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz,
      ← intervalIntegral.sum_integral_adjacent_intervals hi]
  refine Finset.sum_congr rfl fun m hw => ?_
  have hk := mem_range.mp hw
  have hl := ha m hk
  have hr := hl.trans (hm m hk)
  have eq : Set.EqOn f (fun t => (q g (D.z m):ℝ) * (1/t)) (Set.Ico (D.z m) (D.z (m+1))) :=
    fun t ht => by simp only [f,h.on_cell g m hk t ht,mul_one_div]
  rw [intervalIntegral.integral_of_le (hm m hk).le,← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico eq,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hm m hk).le,intervalIntegral.integral_const_mul,
    integral_one_div_of_pos hl hr,Real.log_div hr.ne' hl.ne']

omit [IsGalois ℚ E] in
theorem massLeaf1575 (p : Plan d G) (hc : currentBands d p) (i : ↥d.positiveMass) (l : L) :
    nominal268 (p.current i) l = B (SlotEnergy.indicator d.marked i.val l) := by
  rw [nominal268,← Finset.sum_filter,current_by_label,B]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [massGrid1575 (d.leafStep i.val l) g,← current_mesh d p hc i l g Real.log]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact Real.log_div (z.2.2.pos.trans z.2.2.lt).ne' z.2.2.pos.ne'

omit [IsGalois ℚ E] in
theorem massActive1575 (p : Plan d G) (hc : currentBands d p) (c : Alphabet d) :
    (∑ l, nominal268 (now d p c) l) / (Module.finrank ℚ E:ℝ) = activeMass1557 d c := by
  rcases c with (i|b)|s
  · change (∑ l, nominal268 (p.current i) l) / (Module.finrank ℚ E:ℝ) =
      B (counts d.marked i.val) / (Module.finrank ℚ E:ℝ)
    apply congrArg (· / (Module.finrank ℚ E:ℝ))
    simp_rw [massLeaf1575 d p hc i]
    unfold B
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← integral_finsetSum _ (fun l _ => Mesh.intB (d.leafStep i.val l) g)]
    simp only [counts,Nat.cast_sum,Finset.sum_div]
  · simp [now,nominal268,activeMass1557,scaledMass]
  · simp [now,nominal268,activeMass1557]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.massGrid1575
#print axioms Erdos366.Skeleton.Neutral.massLeaf1575
#print axioms Erdos366.Skeleton.Neutral.massActive1575
