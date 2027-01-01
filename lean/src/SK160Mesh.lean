import SK160MeshBase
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

variable (p : Plan d G) (hp : currentBands d p)
  (i : ↥d.positiveMass) (l : L) (g : Gal(E/ℚ))

include hp in
private theorem bandClip (I : Band) (hI : (l,g,I) ∈ p.current i) (H : ℝ → ℝ) :
    H I.hi - H I.lo =
      ∑ m ∈ range d.mesh.N, if d.mesh.z m ∈ I then
          H (d.mesh.z (m+1)) - H (d.mesh.z m) else 0 := by
  have hstep := d.leafStep i.val l
  have active (u : ℝ) (hu : u ∈ I) : SlotEnergy.indicator d.marked i.val l g u = 1 := by
    exact ite_eq_left (((hp i l g).1 _ (I.mem_pos hu)).mpr ⟨I,hI,hu⟩)
  have inside (u : ℝ) (hu : u ∈ I) : u ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) := by
    by_contra h
    exact one_ne_zero ((active u hu).symm.trans (hstep.off_grid g u (I.mem_pos hu) h))
  have low := inside _ I.lo_mem
  have high : I.hi ≤ d.mesh.z d.mesh.N := by
    by_contra! he
    exact lt_irrefl _ (inside _ ⟨low.2.le,he⟩).2
  let F := fun m => H (min I.hi (max I.lo (d.mesh.z m)))
  have f0 : F 0 = H I.lo := by simp only [F, max_eq_left low.1, min_eq_right I.lt.le]
  have fn : F d.mesh.N = H I.hi := by
    simp only [F, max_eq_right low.2.le, min_eq_left high]
  rw [← fn, ← f0, ← Finset.sum_range_sub F]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := mem_range.mp hm
  have hz := hstep.increasing (show m ≤ d.mesh.N from hm'.le)
    (show m+1 ≤ d.mesh.N from hm') (Nat.lt_succ_self m)
  have hcell (t : ℝ) (ht : t ∈ Set.Ico (d.mesh.z m) (d.mesh.z (m+1))) (htI : t ∈ I) :
      I.lo ≤ d.mesh.z m ∧ d.mesh.z (m+1) ≤ I.hi := by
    let J : Band := ⟨d.mesh.z m,d.mesh.z (m+1),
      hstep.positive.trans_le (hstep.increasing.monotoneOn (Nat.zero_le _) hm'.le
          (Nat.zero_le m)),hz⟩
    have hj (u : ℝ) (hu : u ∈ J) : d.marked i.val l g u := by
      have hv := (hstep.on_cell g m hm' u hu).trans
        ((hstep.on_cell g m hm' t ht).symm.trans (active t htI))
      by_contra h
      simp [SlotEnergy.indicator,h] at hv
    obtain ⟨K,hK,hle⟩ := current_cover d p hp i l g J hj
    have he := current_same d p hp i l g hI hK htI (hle (show t ∈ J from ht))
    subst K
    exact Band.le_iff.mp hle
  by_cases h : d.mesh.z m ∈ I
  · obtain ⟨hl,hr⟩ := hcell _ ⟨le_rfl,hz⟩ h
    simp only [ite_eq_left h,F,max_eq_right hl,max_eq_right (hl.trans hz.le),
      min_eq_right hr,min_eq_right h.2.le]
  · rw [ite_eq_right h]
    by_cases hl : d.mesh.z m < I.lo
    · have hh : d.mesh.z (m+1) ≤ I.lo := by
        by_contra! he
        exact hl.not_ge (hcell _ ⟨hl.le,he⟩ I.lo_mem).1
      simp only [F,max_eq_left hl.le,max_eq_left hh,sub_self]
    · have hh : I.hi ≤ d.mesh.z m := le_of_not_gt (fun he => h ⟨le_of_not_gt hl,he⟩)
      simp only [F, min_eq_left (hh.trans (le_max_right _ _)),
        min_eq_left ((hh.trans hz.le).trans (le_max_right _ _)),sub_self]

include hp in
/-- Exact refinement on a single label. Endpoints suffice, so H needs
no regularity assumptions even where adjacent mesh cells share a boundary. -/
theorem current_mesh (H : ℝ → ℝ) :
    (∑ z ∈ (p.current i).filter (fun z => z.1 = l ∧ z.2.1 = g),
      (H z.2.2.hi - H z.2.2.lo)) =
    ∑ m ∈ range d.mesh.N, (SlotEnergy.indicator d.marked i.val l g (d.mesh.z m) : ℝ) *
      (H (d.mesh.z (m+1)) - H (d.mesh.z m)) := by
  let U := (p.current i).filter (fun z => z.1 = l ∧ z.2.1 = g)
  let F := fun m => H (d.mesh.z (m+1)) - H (d.mesh.z m)
  trans ∑ z ∈ U, ∑ m ∈ range d.mesh.N, if d.mesh.z m ∈ z.2.2 then F m else 0
  · refine Finset.sum_congr rfl fun ⟨s,a,I⟩ hz => ?_
    obtain ⟨hI,hs,ha⟩ := mem_filter.mp hz
    change s = l at hs
    change a = g at ha
    subst s a
    exact bandClip d p hp i l g I hI H
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hpos := d.mesh.positive.trans_le (d.mesh.increasing.monotoneOn (Nat.zero_le _)
    (mem_range.mp hm).le (Nat.zero_le m))
  by_cases h : d.marked i.val l g (d.mesh.z m)
  · obtain ⟨I,hI,hz⟩ := ((hp i l g).1 _ hpos).mp h
    rw [Finset.sum_eq_single_of_mem (l,g,I) (show (l,g,I) ∈ U from
      mem_filter.mpr ⟨hI,rfl,rfl⟩)]
    · simp [SlotEnergy.indicator,h,hz,F]
    rintro ⟨s,a,J⟩ hJ hne
    obtain ⟨hj,hs,ha⟩ := mem_filter.mp hJ
    change s = l at hs
    change a = g at ha
    subst s a
    apply ite_eq_right
    intro hu
    have he := current_same d p hp i l g hj hI hu hz
    exact hne (by rw [he])
  · simp only [SlotEnergy.indicator,ite_eq_right h,Nat.cast_zero,zero_mul]
    refine Finset.sum_eq_zero fun ⟨s,a,J⟩ hJ => ?_
    obtain ⟨hj,hs,ha⟩ := mem_filter.mp hJ
    change s = l at hs
    change a = g at ha
    subst s a
    exact ite_eq_right (fun hu => h (((hp i l g).1 _ hpos).mpr ⟨J,hj,hu⟩))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.current_mesh
