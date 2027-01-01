import B57Targets
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise Erdos366.Chain
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Fintype ι]
variable (ρ : ι → ℝ) (T : Matrix n n ℂ) (bs : List (Link ι n))
  (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)

/-- Pick the same entry for both positions, without dividing by two
in the coefficient ring. -/
def copyTriangle {S : Type} (g : n → n → S) : Matrix n n S :=
  Matrix.of fun i j => if Fintype.equivFin n i ≤ Fintype.equivFin n j then g i j else g j i

omit [DecidableEq n] in
theorem copy_symmetric {S : Type} (g : n → n → S) : (copyTriangle g).IsSymm := by
  ext i j
  simp only [copyTriangle,Matrix.transpose_apply,Matrix.of_apply]
  rcases lt_trichotomy (Fintype.equivFin n i) (Fintype.equivFin n j) with h | h | h
  · rw [ite_eq_right h.not_ge,ite_eq_left h.le]
  · rw [(Fintype.equivFin n).injective h]
  rw [ite_eq_left h.le,ite_eq_right h.not_ge]

/-- Spectral 4450–4471. Uniform entrywise approximation of the fixed
offset and the symmetric matrix, both with exact zero constants. -/
theorem cover (σ : R →+* ℂ) (hd : DenseRange σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r Z, Covers ρ T bs e μ c σ δ r Z := by
  let : CompactSpace (↥(disk ρ)) := isCompact_iff_compactSpace.mp (disk_compact ρ)
  obtain ⟨hv,hm⟩ := target_ap ρ T bs e μ c σ hd
  obtain ⟨h0,hm0⟩ := target_zero ρ T bs e μ c
  have hu (i : n) := approx_zero (disk ρ) σ hd (zero_in_disk ρ)
    (f := fun z => offset ρ T bs e μ c z i) (hv i) (congrFun h0 i) hδ
  have hg (i j : n) := approx_zero (disk ρ) σ hd (zero_in_disk ρ)
    (f := fun z => tensor ρ T bs e μ c z i j) (hm i j)
    (congrArg (fun b : Matrix n n ℂ => b i j) hm0) hδ
  choose r hr0 hr using hu
  choose g hg0 hg' using hg
  refine ⟨r,copyTriangle g,hr0,?_,copy_symmetric g,?_⟩
  · intro i j
    simp only [copyTriangle,Matrix.of_apply]
    split <;> exact hg0 _ _
  intro z hz
  refine ⟨fun i => hr i z hz,?_⟩
  intro i j
  simp only [copyTriangle,Matrix.of_apply]
  split
  · exact hg' i j z hz
  have h : tensor ρ T bs e μ c z j i = tensor ρ T bs e μ c z i j :=
    congrArg (fun b : Matrix n n ℂ => b i j) (tensor_symm ρ T bs e μ c hz).eq
  rw [← h]
  exact hg' j i z hz

end
end Erdos366.Head

