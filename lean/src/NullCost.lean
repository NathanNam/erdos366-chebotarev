import NullLeaves

/-! Dispersion at finite truncation on the actual packet interface.
Each common indicator is repeated Z times. Further leaves have total
share 1/(Z+1) and encode the extension by addition. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
open Net
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y c d : K}
namespace Tail
variable {r k : ℕ}

theorem finite_cost (D : Inputs x y P S (Leaves r k) n)
    (s : P → Aut K → ℝ → Prop) (b : Marks K P (Fin (2^k)))
    (hd : D.depth = depth r k) (hm : D.marked = marks s b) (i : P) :
    leafCost D.build.data (Module.finrank ℚ K) (fieldDisc K) i -
      energy D.build.data (Module.finrank ℚ K) (fieldDisc K) (packet D.build.data i) =
    (copies r:ℝ)*((copies r:ℝ)+1) * D.mesh.value (bit (s i)) +
      (2:ℝ)^(r+k) * (∑ j, D.mesh.value (indicator b i j)) -
      D.mesh.value (combined r (bit (s i)) (counts b i)) := by
  change (∑ l, D.mesh.value (indicator D.marked i l) / ((2:ℝ)^D.depth l)⁻¹) -
    D.mesh.value (counts D.marked i) = _
  rw [hd,hm,marked_count,Fintype.sum_sum_type]
  change ((∑ _ : Fin (copies r), D.mesh.value (bit (s i)) / ((2:ℝ)^r)⁻¹) +
    (∑ j, D.mesh.value (indicator b i j) / ((2:ℝ)^(r+k))⁻¹)) - _ = _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_inv_eq_mul,
    ← sum_mul,count_real]
  ring

end Tail
end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
open Tail
#print axioms finite_cost
