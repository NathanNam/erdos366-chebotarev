import SpliceFloor

/-! The initial orders are constant on the symmetric rows, so the
common log length in their input prices may be chosen freely. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}

variable {S : Type} [Fintype S]

def scaled (L : ℝ) (X : Matrix (Coord n S) (Coord n S) K) (τ : K →ₐ[ℚ] ℂ) (r : S → ℝ) :=
  Matrix.of fun i j => (Real.exp (-coordsPrice n r L i) : ℂ) *
    τ (X i j) * (Real.exp (extras n r j) : ℂ)

theorem scaled_entry (L : ℝ) (X : Matrix (Coord n S) (Coord n S) K) (r : S → ℝ)
    (x y c d : K) (g : Aut K) (τ : K →ₐ[ℚ] ℂ) (i j : Coord n S) :
    observer (scaled L X τ r) x y c d g τ i j =
    (Real.exp (-coordsPrice n r L i) : ℂ) * τ (reading X x y c d g i j) *
      (Real.exp (coordsPrice n r (archLog (g.symm x) (g.symm y) τ) j) : ℂ) := by
  let δ := -coordsPrice n r L i + coordsPrice n r 0 i
  have he : (Real.exp (-coordsPrice n r L i) : ℂ) =
      (Real.exp δ : ℂ) * (Real.exp (-coordsPrice n r 0 i) : ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    simp [δ]
  have hf (k) : scaled L X τ r i k = (Real.exp δ : ℂ) * rescale X τ r i k := by
    simp only [scaled,rescale,Matrix.of_apply,he,mul_assoc]
  have hm : observer (scaled L X τ r) x y c d g τ i j =
      (Real.exp δ : ℂ) * observer (rescale X τ r) x y c d g τ i j := by
    simp only [observer,Matrix.of_apply,hf,mul_assoc,← Finset.mul_sum]
  rw [hm,rescale_entry,he]
  simp only [mul_assoc]

omit [Field K] [NumberField K] in
theorem initial_cost (A : Net K Z n) (p : Z → Spec) (z : Z) (k : ℕ) (r : A.S → ℝ) (L : ℝ) :
    subtotal (A.incoming p z) (coordsPrice n r L) k =
    subtotal (A.incoming p z) (coordsPrice n r 0) k := by
  unfold Net.incoming coordsPrice
  rw [fullSubtotal,fullSubtotal]
  exact congrArg (· + subtotal (A.src z) r k) (gs_initial n k ((p z).base n) L)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms scaled_entry
#print axioms initial_cost
