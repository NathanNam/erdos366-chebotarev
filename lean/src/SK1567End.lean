import SK1566End
import SK183BandFacts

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Finset Real
variable (M : Rows d) (j : Fin (Count d)) (g : Gal(E/ℚ)) (c : ℝ) (hc : 0 < c)

def piece1567 (m : Fin d.mesh.N) : Band :=
  ⟨d.mesh.z m.val,d.mesh.z (m.val+1),bandPos183 d.mesh m.isLt.le,
   d.mesh.increasing m.isLt.le m.isLt (Nat.lt_succ_self _)⟩

def middle1567 (m : Fin d.mesh.N) := (d.mesh.z m.val + d.mesh.z (m.val+1)) / 2

def live1567 := univ.filter fun m : Fin d.mesh.N =>
  0 < order1566 d M j g (middle1567 d m)

omit [IsGalois ℚ E] in
theorem disjoint1567 {i l : Fin d.mesh.N} (hil : i ≠ l) :
    Disjoint ((piece1567 d i).scale c hc : Set ℝ) ((piece1567 d l).scale c hc : Set ℝ) := by
  refine Set.disjoint_left.mpr fun y hi hl => ?_
  have a := Band.mem_iff.mp (((piece1567 d i).mem_scale c hc).mp hi)
  have b := Band.mem_iff.mp (((piece1567 d l).mem_scale c hc).mp hl)
  change d.mesh.z i.val ≤ y/c ∧ y/c < d.mesh.z (i.val+1) at a
  change d.mesh.z l.val ≤ y/c ∧ y/c < d.mesh.z (l.val+1) at b
  rcases lt_or_gt_of_ne hil with h|h
  · exact a.2.not_ge ((d.mesh.increasing.monotoneOn i.isLt l.isLt.le h).trans b.1)
  · exact b.2.not_ge ((d.mesh.increasing.monotoneOn l.isLt i.isLt.le h).trans a.1)

omit [IsGalois ℚ E] in
theorem bounded1567 (m : Fin d.mesh.N) (x : ℝ) (hx : x ∈ (piece1567 d m).scale c hc) :
    log (d.mesh.z 0) ≤ log x - log c ∧ log x - log c ≤ log (d.mesh.z d.mesh.N) := by
  have hx₀ := ((piece1567 d m).scale c hc).pos.trans_le (Band.mem_iff.mp hx).1
  have h := Band.mem_iff.mp (((piece1567 d m).mem_scale c hc).mp hx)
  change d.mesh.z m.val ≤ x/c ∧ x/c < d.mesh.z (m.val+1) at h
  rw [← Real.log_div hx₀.ne' hc.ne']
  exact ⟨Real.log_le_log d.mesh.positive
      ((d.mesh.increasing.monotoneOn (Nat.zero_le _) m.isLt.le (Nat.zero_le _)).trans h.1),
    Real.log_le_log (div_pos hx₀ hc)
      (h.2.le.trans (d.mesh.increasing.monotoneOn m.isLt (le_refl d.mesh.N) m.isLt))⟩

omit [IsGalois ℚ E] in
theorem credit1567 :
    (∑ σ : Gal(E/ℚ), ∑ m ∈ live1567 d M j σ,
      (order1566 d M j σ (middle1567 d m):ℝ) * ((piece1567 d m).scale c hc).len) =
    deduction d M j := by
  rw [priced1566]
  refine sum_congr rfl fun σ _ => ?_
  unfold live1567
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [Band.len_scale]
  by_cases h : 0 < order1566 d M j σ (middle1567 d m)
  · rw [ite_eq_left h]
    rfl
  · have h₀ := Nat.eq_zero_of_not_pos h
    rw [ite_eq_right h]
    change 0 = (order1566 d M j σ (middle1567 d m):ℝ) * _
    rw [h₀,Nat.cast_zero,zero_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.piece1567
#print axioms Erdos366.Skeleton.Neutral.middle1567
#print axioms Erdos366.Skeleton.Neutral.live1567
#print axioms Erdos366.Skeleton.Neutral.disjoint1567
#print axioms Erdos366.Skeleton.Neutral.bounded1567
#print axioms Erdos366.Skeleton.Neutral.credit1567
