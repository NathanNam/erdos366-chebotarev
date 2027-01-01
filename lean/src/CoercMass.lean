import VarianceCost

/-! The square mass of a step profile is the diagonal of an explicit
bilinear form on the space of signed arrays of cell values. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000

abbrev CellArray (G : Type) (H : Mesh) := G → Fin H.N → ℝ

def sampleCells {G : Type} (H : Mesh) (q : Profile G) : CellArray G H :=
  fun g m => q g (H.z m.val)

def cellMass (G : Type) [Fintype G] (H : Mesh) :
    CellArray G H →ₗ[ℝ] CellArray G H →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y =>
    ∑ g, ∑ i : Fin H.N, x g i * y g i * (1/H.z i.val - 1/H.z (i.val+1)))
    (by intros; simp only [Pi.add_apply,add_mul,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum])
    (by intros; simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro i _
      ring)

theorem cell_mass_eq {G : Type} [Fintype G] {H : Mesh} {q : Profile G} (hq : H.Step q) :
    cellMass G H (sampleCells H q) (sampleCells H q) = R2 q := by
  rw [R2_mesh hq]
  simp only [cellMass,LinearMap.mk₂_apply,sampleCells]
  apply sum_congr rfl
  intro g _
  simp_rw [sq]
  exact Fin.sum_univ_eq_sum_range
    (fun i => (q g (H.z i):ℝ) * q g (H.z i) * (1/H.z i - 1/H.z (i+1))) H.N

variable {K L P : Type} [Field K] [NumberField K] [Fintype L]

theorem sample_counts (H : Mesh) (a : Marks K P L) (i : P) :
    sampleCells H (counts a i) = ∑ l, sampleCells H (indicator a i l) := by
  funext g m
  simp only [sampleCells,counts,Nat.cast_sum,Finset.sum_apply]

/-- The hypothesis concerns all signed vectors on the chosen mesh.
The agreement with the energy is required on every integral step profile,
independently of the construction, degree and leaf assignments. -/
def CellCoercivity (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (H : Mesh) (μ : ℝ) : Prop :=
  ∃ Q : CellArray (Aut K) H →ₗ[ℝ] CellArray (Aut K) H →ₗ[ℝ] ℝ,
    (∀ q : Profile (Aut K), H.Step q → Q (sampleCells H q) (sampleCells H q) = H.value q) ∧
    ∀ w, μ * cellMass (Aut K) H w w ≤ Q w w

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms cell_mass_eq
#print axioms sample_counts
#print axioms CellCoercivity
