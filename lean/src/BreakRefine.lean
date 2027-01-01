import BreakFloor

/-! Transport the compact core data to a mesh containing all its cuts.
This transports the profile itself, without claiming energy invariance. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000


def endpoints (E : Mesh) : Finset ℝ := (range (E.N+1)).image E.z

theorem find_interval (z : ℕ → ℝ) {x : ℝ} (h : z 0 ≤ x) (k : ℕ) (hk : x < z k) :
    ∃ i < k, x ∈ Set.Ico (z i) (z (i+1)) := by
  induction k with
  | zero => exact False.elim (not_lt.mpr h hk)
  | succ k ih =>
    by_cases h' : x < z k
    · obtain ⟨i,hi,hx⟩ := ih h'
      exact ⟨i,Nat.lt_succ_of_lt hi,hx⟩
    · exact ⟨k,Nat.lt_succ_self _,le_of_not_gt h',hk⟩

theorem refine_step {D E : Mesh} (h0 : D.z 0 = 1)
    (he : E.z 0 = 1) (hx : E.z E.N ≤ D.z D.N) (h : Uncut D (endpoints E))
    {G : Type} {q : Profile G} (hq : E.Step q) : D.Step q := by
  refine ⟨D.positive,D.increasing,?_,?_⟩
  · intro g m hm u hu
    have hv := cell_bounds h0 rfl hm hu
    have hl := he.le.trans hv.1
    by_cases h' : D.z m < E.z E.N
    · obtain ⟨i,hi,hv'⟩ := find_interval E.z hl E.N h'
      have hi' : E.z (i+1) ∈ endpoints E :=
        mem_image.mpr ⟨i+1,mem_range.mpr (Nat.succ_lt_succ hi),rfl⟩
      have hu' : u < E.z (i+1) := lt_of_not_ge (fun hh =>
        (not_le.mpr hv'.2) (h m hm u hu _ hi' hh))
      exact (hq.on_cell g i hi u ⟨hv'.1.trans hu.1,hu'⟩).trans
        (hq.on_cell g i hi _ hv').symm
    · have hl' := le_of_not_gt h'
      have hvpos : 0 < D.z m := E.positive.trans_le hl
      rw [hq.off_grid g u (hvpos.trans_le hu.1) (fun hh => (not_lt.mpr (hl'.trans hu.1)) hh.2),
        hq.off_grid g _ hvpos (fun hh => (not_lt.mpr hl') hh.2)]
  · intro g t ht ht'
    exact hq.off_grid g t ht (fun hmem => ht' ⟨h0.le.trans (he.ge.trans hmem.1),hmem.2.trans_le hx⟩)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms refine_step
