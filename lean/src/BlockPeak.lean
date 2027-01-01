import BlockRigidity

/-! A test on actual input counts at a specific frequency. -/
namespace Global366.SlotEnergy.Component.SymBlock
open GainLink.Packet Profile366
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem peak_eq (n : ℕ) : peak n = 2*n := by
  have he : Trace.cut 192 2 = 1 := by
    norm_num [Trace.cut,Trace.raw,Trace.first,Trace.second,Trace.carry]
  simp [peak,Global366.Orders.offset,he]

variable {K P S L : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype P] [Fintype S] [Fintype L] {n : ℕ} {Z u : K}

theorem counts_required (D : Inputs (1-u) (Z-Z^2*u) P S L n)
    (hn : 0 < n) (φ : K →+* ℂ) (hnr : notReal (φ Z) (φ u)) :
    ∃ i j, i ≠ j ∧
      2*n ≤ counts D.marked i (base K) 2 ∧ counts D.marked i (conjugator φ).symm 2 < 2*n ∧
      2*n ≤ counts D.marked j (conjugator φ).symm 2 ∧ counts D.marked j (base K) 2 < 2*n := by
  obtain ⟨⟨i,hi,hj⟩,⟨j,hr,hs⟩⟩ := active_both D.flag hn φ (mark_differs φ hnr)
  have hij : i ≠ j := by
    rintro rfl
    exact (not_lt.mpr hi) hs
  rw [peak_eq] at hi hj hr hs
  exact ⟨i,j,hij,hi,hj,hr,hs⟩

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms peak_eq
#print axioms counts_required
