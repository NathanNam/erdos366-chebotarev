import Y69AlgScalar

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L62 Global366.Jet.L63 OAI.NumberTheory.Beal.Jets


open Erdos366.Jets

/-- A single multiplier selected at the largest cutoff gives complementary
scalar series at every smaller cutoff. Both are in the preprint's natural units. -/
theorem paired_series {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (s : ℤ) (g : Fontaine.Branch p E) {j n L : ℕ} {w : Tilt p} (hw : w ≠ 0)
    (hE : (p.val:ℝ)^s * nu p w ≤ (n:ℝ)*Real.log p.val) (hL : j+n-1 ≤ L) :
    ∃ η : (prism p).R E, ∀ z : Tilt p, z ≠ 0 → nu p z ≤ nu p w →
      η * (slotXi (prism p) s g)^j ∈ floorIdeal E z L ∧
      ScalarSeries z L ((slotXi (prism p) s g)^j) ((j:ℝ)*nu p z) ∧
      ScalarSeries z L η (((Fintype.card (Over.Ix E):ℝ)*L - j)*nu p z) := by
  let S := (prism p).R E
  let _ := slot_free (prism p) E
  obtain ⟨η,hη⟩ := top_multiplier (prism p) (algebraMap (prism p).A S) s
    (slotEv (prism p) s g) (slotXi (prism p) s g) (slotEv_incl (prism p) s g)
    (slotEv_zero (prism p) s g) (bracket_mem p w) (bracket_ne_zero p hw)
    (precision_units p s w n hE) (show j+n ≤ L+1 by omega)
  refine ⟨η,fun z hz hzw => ?_⟩
  have hdiv : cutoff p S z ∣ (p.val : S)^L - η * (slotXi (prism p) s g)^j :=
    (map_dvd (algebraMap (prism p).A S) (cutoff_dvd p hz hw hzw)).trans hη
  have hc : ∀ a : S, η * a ∈ floorIdeal E z L ↔ a ∈ slotJet s g z j :=
    fixed_colon (regular_p p S hz) hdiv
  have hEz : (p.val:ℝ)^s * nu p z ≤ (n:ℝ)*Real.log p.val :=
    (mul_le_mul_of_nonneg_left hzw (scale_pos p s).le).trans hE
  have hf := floor_le s g hz hz le_rfl hEz hL
  exact ⟨(hc _).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)),
    two_series s g hz hf η hc⟩

end
end Erdos366.Cyclic
