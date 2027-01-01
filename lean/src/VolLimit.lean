import VolDefect

/-! The limiting active matrix is built at each embedding. Convergence
of its entries suffices, even when no finite approximant is orthogonal. -/
namespace Global366.SlotEnergy.Component.Volume
open Filter Finset
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I]

def Approaches (A : ℕ → Matrix I I ℂ) : Prop :=
  ∃ B : Matrix I I ℂ, Built B ∧ ∀ i j, Tendsto (fun l => A l i j) atTop (𝓝 (B i j))

theorem log_limit {A : ℕ → Matrix I I ℂ} (h : Approaches A) :
    Tendsto (fun l => ln (A l)) atTop (𝓝 0) := by
  obtain ⟨B,hB,he⟩ := h
  have hd : Tendsto (fun l => (A l).det) atTop (𝓝 B.det) := by
    simp only [Matrix.det_apply']
    apply tendsto_finsetSum
    intro σ _
    exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => he _ _)
  have hl := hd.norm.log (show ‖B.det‖ ≠ 0 by rw [hB.norm_det]; norm_num)
  rw [hB.norm_det, Real.log_one] at hl
  exact hl

end
end Global366.SlotEnergy.Component.Volume
#print axioms Global366.SlotEnergy.Component.Volume.log_limit
